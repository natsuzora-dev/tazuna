import Tazuna.Prove.Samples.Small
import Tazuna.Keep.Run
import Tazuna.Smt.Examples
import Tazuna.Z3

/-! Whether z3 and the engine mean the same by a script, which no theorem can say: each operator, given values, has
in z3 the value that `sop` gives it and no other. And whether an answer that is not `unsat` proves nothing. -/

namespace EngineCheck.Solver

open Tazuna Tazuna.Smt Tazuna.Prove
open Gleam (Str)

private def shape : Alts := .more .nil (.more (.cons .int .nil) (.one (.cons .str (.cons .bool .nil))))

private def int (n : Int) : SVal := .num n
private def none_ : SVal := .dat 0 []
private def one (n : Int) : SVal := .dat 1 [int n]
private def two (s : Str) (b : Bool) : SVal := .dat 2 [.txt s, .tf b]
private def last : Str := ⟨.singleton (.ofNat Gleam.maxChar), by decide⟩

private def sortOf : SVal → Srt
  | .num _ => .int
  | .tf _ => .bool
  | .txt _ => .str
  | .dat .. => .dt shape

private def bools : List (List SVal) := [[.tf true, .tf true], [.tf true, .tf false], [.tf false, .tf true], [.tf false, .tf false]]

private def numbers : List (List SVal) :=
  [(7, 2), (-7, 2), (7, -2), (-7, -2), (-6, 3), (6, -3), (0, 5), (1, 2), (2, 2), (12345678901234567890, 11)].map
    fun (a, b) => [int a, int b]

/-- What each operator is given. Where the standard leaves the value open, by a zero or at another constructor,
there is nothing to compare. -/
private def given : SOp Alts → List (List SVal)
  | .add | .sub | .mul | .div | .mod | .le | .lt => numbers
  | .eq => numbers ++ bools ++
      [[.txt str!"a", .txt str!"a"], [.txt str!"a", .txt str!"A"], [.txt str!"\u00e9", .txt str!"e\u0301"], [.txt str!"😀", .txt str!"😁"],
       [none_, none_], [none_, one 0], [one 1, one 1], [one 1, one 2], [two str!"a" true, two str!"a" false]]
  | .and | .or | .imp => bools
  | .not => [[.tf true], [.tf false]]
  | .ite => [[.tf true, int 1, int 2], [.tf false, .txt str!"a", .txt str!"b"], [.tf true, one 1, none_]]
  | .strLen => [.txt str!"", .txt str!"a", .txt str!"😀", .txt str!"e\u0301", .txt str!"\\u{41}", .txt str!"\"\"\n\\", .txt str!"\u0000", .txt last].map ([·])
  | .strApp => [[.txt str!"", .txt str!""], [.txt str!"a", .txt str!"b"], [.txt str!"\\u{4", .txt str!"1}"], [.txt str!"\"", .txt str!"\""]]
  | .mk _ 0 => [[]]
  | .mk _ 1 => [[int 3]]
  | .mk .. => [[.txt str!"a", .tf true]]
  | .fld _ 1 _ => [[one 3]]
  | .fld .. => [[two str!"a" true]]
  | .tst .. => [[none_], [one 1], [two str!"" false]]

private def operators : List (SOp Alts) :=
  Text.operators.map (·.2) ++ (List.range 3).map (.mk shape) ++ [.fld shape 1 0, .fld shape 2 0, .fld shape 2 1] ++
    (List.range 3).map (.tst shape)

mutual

private def put : SVal → StateM (Array Command) Arg
  | .num n => return .int n
  | .tf b => return .bool b
  | .txt s => return .txt s
  | .dat k xs => do
    let args ← puts xs
    let name := (← get).size
    modify (·.push (.define name (.dt shape) (.app (.mk shape k) args)))
    return .name name

private def puts : List SVal → StateM (Array Command) (List Arg)
  | [] => return []
  | x :: xs => return (← put x) :: (← puts xs)

end

private def script (o : SOp Alts) (xs : List SVal) (value : SVal) (is : Bool) : List Command :=
  let (said, defs) := (do
    let args ← puts xs
    let want ← put value
    let n := (← get).size
    modify (· ++ #[.define n (sortOf value) (.app o args), .define (n + 1) .bool (.app .eq [.name n, want]),
      .define (n + 2) .bool (.app .not [.name (n + 1)])])
    return .assert (.name (if is then n + 1 else n + 2)) : StateM (Array Command) Command).run #[]
  .datatype shape :: defs.toList ++ [said]

private def asked (z : Prove.Solver) (cs : List Command) : IO String := do
  let some t := Smt.text cs | throw (.userError "a script that is no text")
  return (← z.answer (Prove.header {} ++ t)).trimAscii.toString

private def operatorsAgree (z : Prove.Solver) : IO Bool := do
  let mut ok := true
  for o in operators do
    for xs in given o do
      let value := sop o xs
      let says := (← asked z (script o xs value true), ← asked z (script o xs value false))
      if says != ("sat", "unsat") then
        IO.println s!"z3 has another value for {repr (Smt.text (script o xs value true))}: {says}"
        ok := false
  return ok

private def examplesAgree (z : Prove.Solver) : IO Bool := do
  let mut ok := true
  for (cs, want) in Examples.answers do
    let says ← asked z cs
    if says != want then
      IO.println s!"z3 says {says}, not {want}, to {repr (Smt.text cs)}"
      ok := false
  return ok

/-- A solver whose search finds no state, and that prints these lines to the script that it is then asked alone. -/
private def player (lines : List String) (ends : Bool) (lineEnd : String) : IO Prove.Solver := do
  let left ← IO.mkRef ([] : List String)
  return {
    send := fun s => do
      let mut says := []
      let mut stops := false
      for l in s.splitOn "\n" do
        if l == "(check-sat)" then (says, stops) := (lines, ends)
        if l.startsWith "(check-sat-assuming" then (says, stops) := (["unsat" ++ lineEnd], false)
        if l.startsWith "(get-unsat-assumptions" then (says, stops) := (["()" ++ lineEnd], false)
        if l.startsWith "(echo \"" then
          left.modify (· ++ says ++ if stops then [] else [((l.drop 7).dropEnd 2).toString ++ lineEnd])
    line := left.modifyGet fun
      | [] => ("", [])
      | l :: ls => (l, ls)
    lineEnd }

private def outcomeOf (z : Prove.Solver) : IO String := do
  let some c := Small.cases.head? | throw (.userError "no sample")
  let (r, _) ← try z.run {} (prove (left := []) {} c.question.said) catch e => return s!"stops: {e}"
  return match r.1 with
    | .proved .. => "proved"
    | .noProof (.gaveUp why) => s!"{(repr why).pretty}"
    | .noProof _ => "open"

private def onlyUnsatProves : IO Bool := do
  let mut ok := true
  let unread := "Tazuna.Prove.Why.unread"
  let limit := "Tazuna.Prove.Why.noAnswer 10000000"
  for (lines, ends, lineEnd, want) in [(["unsat\n"], false, "\n", "proved"), (["sat\n"], false, "\n", unread),
      (["unknown\n"], false, "\n", limit), (["unsat\n", "(error \"line 1\")\n"], false, "\n", unread),
      (["(error \"unsat\")\n"], false, "\n", unread), ([], false, "\n", unread),
      (["unsat\n"], true, "\n", "stops: z3 stopped: unsat\n"), ([], true, "\n", "stops: z3 stopped: "),
      -- as z3 ends its lines on Windows, and on no other platform
      (["unsat\r\n"], false, "\r\n", "proved"), (["unknown\r\n"], false, "\r\n", limit),
      (["unsat \r\n"], false, "\r\n", unread), (["unsat\r\n"], false, "\n", unread)] do
    let got ← outcomeOf (← player lines ends lineEnd)
    if got != want then
      IO.println s!"A z3 that prints {repr lines}{if ends then " and ends" else ""}: {got}, not {want}"
      ok := false
  return ok

private def hangs (z : Z3.Running) : IO Bool := do
  let w ← Keep.Worker.of z
  let deaf := { w.solver with send := fun _ => do w.since.set (some (← IO.monoMsNow)) }
  let got ← Keep.watched 300 #[w] (outcomeOf deaf)
  if got != "stops: z3 stopped: " then IO.println s!"A z3 that hangs: {got}"
  return got == "stops: z3 stopped: "

def main (args : List String) : IO UInt32 := do
  unless args.isEmpty do IO.eprintln "engine-check solver"; return 2
  let agree ← (← Tazuna.Z3.beside).run 2 fun zs => match zs.toList with
    | [z, other] => do
      let solver := (← Keep.Worker.of z).solver
      return (← operatorsAgree solver) && (← examplesAgree solver) && (← hangs other)
    | _ => return false
  return if (← onlyUnsatProves) && agree then 0 else 1

end EngineCheck.Solver
