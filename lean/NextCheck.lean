import Next.Check
import Lean.Data.Json.Parser

/-! Reads programs as `next/gleam/dev/read.gleam` writes them, a line for each, and says of each whether it is a spec
or what is wrong with it. `values` gives instead what each public function of a program's root module gives, in the
form that Erlang's `runs:main` writes, and the functions with a meaning of their own that no program uses.
`unlike=<file>` gives for each program those of its functions that give something else than the file says. -/

open Tazuna Tazuna.Check Tazuna.Syntax Tazuna.Core

def ms (ns : Nat) : String := s!"{ns / 1000000}.{(ns / 100000) % 10} ms"

/-- The atom that Gleam makes of a constructor's name. -/
def atomOf (name : String) : String :=
  String.ofList (name.toList.zipIdx.flatMap fun (c, i) => if c.isUpper && i != 0 then ['_', c.toLower] else [c.toLower])

def textOf (s : String) : String :=
  let char (c : Char) : String :=
    if 32 ≤ c.toNat && c.toNat < 127 && c != '"' && c != '\\' then c.toString
    else s!"\\u\{{String.ofList (Nat.toDigits 16 c.toNat)}}"
  s!"\"{String.join (s.toList.map char)}\""

def sorted (xs : List String) : String := ", ".intercalate (xs.mergeSort fun a b => !(b < a))

mutual

/-- The term that Erlang has for a value. What has no order is in the order of its text. -/
def termOf : Ty → Val → String
  | .atom .id, .id (.made step label) => s!"id({step}, {textOf label.1})"
  | .atom .bool, .b x => toString x
  | .atom .str, .s s => textOf s.1
  | .atom _, .n n => toString n
  | .data _ cs, .con k xs => ofCtor cs k xs
  | .list a, .lst xs => s!"[{", ".intercalate (xs.map (termOf a))}]"
  | .bag a, .bag xs => s!"bag({sorted (xs.map (termOf a))})"
  | .table k v, .tbl es => s!"table({sorted (es.map fun e => s!"{termOf k e.1}: {termOf v e.2}")})"
  | _, _ => "?"

def ofCtor : Ctors → Nat → List Val → String
  | .nil, _, _ => "?"
  | .cons n .nil _, 0, _ => atomOf n
  | .cons n fs _, 0, xs => s!"\{{", ".intercalate ((if n.startsWith "#" then [] else [atomOf n]) ++ ofFields fs xs)}}"
  | .cons _ _ r, k + 1, xs => ofCtor r k xs

def ofFields : Fields → List Val → List String
  | .cons _ t r, x :: xs => termOf t x :: ofFields r xs
  | _, _ => []

end

/-- The moments at which a function that takes a step is run, as `runs:main` has them. -/
def moments : List Int := [-86400001, 0, 1700000000123]

def publicOf (p : Program) : List Name :=
  let defs := (p.modules.find? (·.name == p.root)).elim [] (·.defs)
  (((defs.filter (·.isPublic)).map (·.name)).mergeSort fun a b => !(b < a)).map (⟨p.root, ·⟩)

/-- What each gives, by its name and the moment it is run at. -/
def values (p : Program) : Except (Array Finding) (List (Name × String × String)) := do
  (← termsOf p (publicOf p)).flatMapM fun (n, ⟨ctx, t, e⟩) => do
    let name := s!"{n.module}.{n.name}"
    if h : ctx = [] then return [(n, name, termOf t (run e (h ▸ ())))]
    else if h : ctx = [.step] then
      return moments.map fun at_ =>
        let step : Env Run [.step] := (.con 0 [.n at_, .n 3], ())
        (n, s!"{name} at {at_}", termOf t (run e (h ▸ step)))
    else throw #[⟨.bug, none, s!"{name} takes something else than a step"⟩]

def programs (path : String) : IO (List Program) := do
  ((← IO.FS.readFile path).splitOn "\n").filter (!·.isEmpty) |>.mapM fun line =>
    IO.ofExcept ((Lean.Json.parse line).bind Program.ofJson)

def tellAll (p : Program) (fs : Array Finding) : IO Unit := do
  IO.println s!"{p.root}: {fs.size} findings"
  for f in fs do IO.println s!"  {f.show p}"

def main (args : List String) : IO UInt32 := do
  let some path := args.head? | IO.eprintln "next-check <programs.jsonl> [times | values | unlike=<file>]"; return 2
  if args.contains "values" then
    let ps ← programs path
    for p in ps do
      match values p with
      | .ok vs => for (_, name, v) in vs do IO.println s!"{name}: {v}"
      | .error fs => tellAll p fs
    let used := ps.flatMap fun p => usedBy p (publicOf p)
    for (n, _) in builtins.toList do
      if n.module != "tazuna" && !used.contains n then IO.println s!"{n.module}.{n.name} is never used"
    return 0
  if let some a := args.find? (·.startsWith "unlike=") then
    let right := (← IO.FS.readFile (a.drop 7).toString).splitOn "\n"
    for p in ← programs path do
      match values p with
      | .ok vs =>
        let other := vs.filterMap fun (n, name, v) =>
          if right.contains s!"{name}: {v}" then none else some s!"{n.module}.{n.name}"
        IO.println (" ".intercalate other.eraseDups)
      | .error fs => tellAll p fs
    return 0
  for line in (← IO.FS.readFile path).splitOn "\n" do
    if line.isEmpty then continue
    let t0 ← IO.monoNanosNow
    let p ← IO.ofExcept ((Lean.Json.parse line).bind Program.ofJson)
    let t1 ← IO.monoNanosNow
    match check p with
    | .ok ⟨spec, models⟩ =>
      IO.println s!"{p.root}: a spec of {spec.services.length} services and {spec.topics.length} topics, {models.length} models"
    | .error fs => tellAll p fs
    if args.contains "times" then
      let t2 ← IO.monoNanosNow
      IO.println s!"  read {ms (t1 - t0)}, checked {ms (t2 - t1)}"
  return 0
