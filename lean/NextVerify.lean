import Next.Check
import Next.Verify
import Next.Verify.Record
import Lean.Data.Json.Parser

/-! Holds traces against the specs of `next/gleam`. A spec is named by its root module, as `read` writes it.

    next-verify lines                                      the table of the lines of a trace, for the documents
    next-verify <programs.jsonl> rules                     which rules one log of each service can judge
    next-verify <programs.jsonl> verify <root> <trace>..   what `verify` says of each trace
    next-verify <programs.jsonl> record <root> <trace>     the trace with the `out` lines that the spec gives
    next-verify <programs.jsonl> long=<n> <root> <trace>   the time that `verify` takes for the trace's lines after
                                                           each other until there are about `n`, recorded by the spec
    next-verify <programs.jsonl> plain=<n> <root> <trace>  the same with each rule asked as `Meaning` says

For `long`, `@` in a line is the number of the round, and `id%<k>` the `k`th id made in it. A first round of
lines that stand before a line `---` is done once. -/

open Tazuna Tazuna.Check Tazuna.Syntax Tazuna.Core Tazuna.Trace Tazuna.Verify Tazuna.Meaning

def specs (path : String) : IO (List (String × Spec)) := do
  let ls := ((← IO.FS.readFile path).splitOn "\n").filter (!·.isEmpty)
  ls.filterMapM fun line => do
    let p ← IO.ofExcept ((Lean.Json.parse line).bind Program.ofJson)
    match check p with
    | .ok spec => return some (p.root, spec)
    | .error _ => IO.println s!"{p.root}: not a spec"; return none

def nameOf (path : String) : String := (path.splitOn "/").getLast?.elim path id

/-- The service that a trace names, and its `in` lines. -/
def inLines (spec : Spec) (text : String) : Except String (Fin spec.services.length × List InLine) :=
  match readTrace text with
  | .error (l, b) => .error s!"line {l}: {b.json.text}"
  | .ok (name, ls) => match place? Service.name spec.services name with
    | none => .error s!"no service {name}"
    | some i => .ok (i, ls.filterMap fun | (_, .in_ i) => some i | _ => none)

def recorded (spec : Spec) (text : String) : Except String String := do
  let (i, ins) ← inLines spec text
  match record spec.services[i] (spec.others i) ins with
  | .ok ls => return traceText spec.services[i].name ls
  | .error (n, b) => .error s!"in line {n} cannot happen {b.elim "" (·.json.text)}"

variable {ts : Topics}

def ms (ns : Nat) : String := s!"{ns / 1000000} ms"

/-- The `in` lines of round `k`, where each round before made `made` ids. -/
def roundOf (k made : Nat) (line : String) : String :=
  let line := line.replace "@" (toString k)
  match line.splitOn "id%" with
  | [] => line
  | first :: rest => first ++ String.join (rest.map fun part =>
      let ds := part.toList.takeWhile (·.isDigit)
      let n := (String.ofList ds).toNat?.elim 0 id
      s!"id{k * made + n}" ++ String.ofList (part.toList.drop ds.length))

def long (spec : Spec) (n : Nat) (text : String) : Except String String := do
  let ls := (text.splitOn "\n").filter (!·.isEmpty)
  let (header, body) := (ls.take 1, ls.drop 1)
  let (once, body) := if body.contains "---" then (body.takeWhile (· != "---"), (body.dropWhile (· != "---")).drop 1) else ([], body)
  let sample ← recorded spec ("\n".intercalate (header ++ once ++ body.map (roundOf 0 0)))
  let size := (sample.splitOn "\n").length
  -- The labels of a round are those of its new ids: as many as the largest `id%<k>` that it speaks of.
  let made := (body.flatMap fun l => ((l.splitOn "id%").drop 1).filterMap fun p =>
    (String.ofList (p.toList.takeWhile (·.isDigit))).toNat?).foldl max 0
  let rounds := max 1 (n / (size - 2))
  let all := header ++ once ++ (List.range rounds).flatMap fun k => body.map (roundOf k made)
  recorded spec ("\n".intercalate all)

/-- All that is broken in the trace that the spec leaves for these `in` lines, each rule asked as `Meaning` says. -/
def plainly (s : Service ts) (others : List (Party ts)) (r : Recorder ts) : List InLine → List Target → List Target
  | [], broken => broken
  | i :: is, broken => match meansOf r.names.made s others r.seen r.view i, r.play s others i with
    | .ok (some t, _), .ok (_, r') => match t.play r.view with
      | some a => plainly s others r' is (broken ++ a.mine)
      | none => broken
    | _, .ok (_, r') => plainly s others r' is broken
    | _, _ => broken

def main (args : List String) : IO UInt32 := do
  let usage := do IO.eprintln "next-verify lines | <programs.jsonl> (rules | verify | record | long=<n> | plain=<n>) .."; return 2
  match args with
  | ["lines"] =>
      for l in table do IO.println l
      return 0
  | [path, "rules"] =>
      for (root, spec) in ← specs path do
        for i in List.finRange spec.services.length do
          let (s, others) := (spec.services[i], spec.others i)
          let show_ (what : String) (ts : List Target) : IO Unit := do
            for t in ts do IO.println s!"{root} {s.name}: {what} {(Target.json t).text}"
          show_ "judged" (judged s others)
          show_ "judged of what is logged" (judgedPartly s others)
          show_ "not judged" (notJudged s others)
      return 0
  | path :: what :: root :: files =>
      let some (_, spec) := (← specs path).find? (·.1 == root) | IO.eprintln s!"no spec {root}"; return 2
      for file in files do
        let text ← IO.FS.readFile file
        if what == "verify" then IO.println s!"{nameOf file}: {(verify spec text).json.text}"
        else if what == "record" then
          match recorded spec text with
          | .ok t => IO.print t
          | .error e => IO.println s!"{nameOf file}: {e}"
        else if what.startsWith "plain=" then
          match (long spec ((what.drop 6).toString.toNat?.elim 0 id) text).bind (inLines spec) with
          | .error e => IO.println s!"{nameOf file}: {e}"
          | .ok (i, ins) =>
            let t0 ← IO.monoNanosNow
            let v := start spec.services[i] 0
            IO.println s!"{root}, {(plainly spec.services[i] (spec.others i) { view := v } ins []).length} broken"
            let t1 ← IO.monoNanosNow
            IO.eprintln s!"  {ms (t1 - t0)}"
        else if what.startsWith "long=" then
          match long spec ((what.drop 5).toString.toNat?.elim 0 id) text with
          | .error e => IO.println s!"{nameOf file}: {e}"
          | .ok t =>
            let t0 ← IO.monoNanosNow
            let a := match verify spec t with
              | .passed _ => "passed"
              | a => a.json.text
            IO.println s!"{root}, {(t.splitOn "\n").length - 1} lines: {a}"
            let t1 ← IO.monoNanosNow
            IO.eprintln s!"  {ms (t1 - t0)}"
        else return ← usage
      return 0
  | _ => usage
