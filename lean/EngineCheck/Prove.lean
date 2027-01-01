import Tazuna.Check
import Tazuna.Keep.Run
import Tazuna.Prove.Rests
import Tazuna.Prove.Shown
import Tazuna.Prove.Samples.Small

/-! Asks z3 every question that the engine makes of the specs in `texts=<file>`, which
`gleam/dev/tries.gleam` writes, and a few small ones of no spec, and says where an answer is not the one
foreseen.

    engine-check prove texts=<file> [words] [jobs=4] [keep] [-v]

Times, and with `-v` each question, go to stderr: what goes to stdout is the same on every machine and with any
number of z3. Words pick specs by a part of their names. `keep` reads and leaves answers in `build/tazuna`.
`no-premises` leaves out whether what is given has a state. -/

namespace EngineCheck.Prove

open Tazuna Tazuna.Prove Tazuna.Ask
open Tazuna.Keep (Crew Settled)
open Tazuna.Questions (allOf)
open Tazuna.Meaning (Target RuleOf Who)

inductive Suite where
  /-- the rules that have to break, those as it starts, and what the other rules have to rest on -/
  | spec (spec : Core.Spec) (breaks atStart rests : List String)
  | small (cases : List Small.Case)

/-- The specs that `gleam/dev/tries.gleam` wrote, each on a line with the rules that have to break. -/
def fromText (path : String) : IO (List (String × (Unit → Suite))) := do
  ((← IO.FS.readFile path).splitOn "\n").filter (!·.isEmpty) |>.mapM fun line => do
    let j ← IO.ofExcept (Lean.Json.parse line)
    let name ← IO.ofExcept (j.getObjValAs? String "name")
    let breaks ← IO.ofExcept (j.getObjValAs? (List String) "breaks")
    let rests ← IO.ofExcept (j.getObjValAs? (List String) "rests")
    let p ← IO.ofExcept (j.getObjVal? "program" >>= Tazuna.Syntax.Program.ofJson)
    match Tazuna.Check.check p with
    | .ok c => return (name, fun _ => .spec c.spec breaks [] rests)
    | .error fs => throw (IO.userError s!"{name}: {"\n".intercalate (fs.toList.map (·.show p))}")

open Tazuna.Core in
/-- A lamp that is off at first and stays as it is, and has to be on. Each step keeps that, so only the start says
no. `Check` refuses such a spec, so no text comes to this. -/
def lamp : Suite :=
  let breaks := ["lamp.always.it_is_on"]
  .spec (atStart := breaks) (breaks := breaks) (rests := [])
    { topics := [], externals := []
      services := [{ name := "lamp", data := .bool, event := .bool, start := .bool false, apply := Term.v1
                     always := [⟨"it_is_on", Term.v0⟩]
                     commands := [{ name := "look", caller := .bool, payload := .bool, refusal := .nil
                                    allows := .bool true, requires := [], ensures := []
                                    events := .leaf (.ok [Term.v0]) }] }] }

def suites : List (String × (Unit → Suite)) :=
  [("small", fun _ => .small Small.cases), ("a rule that the start breaks", fun _ => lamp)]

def ms (ns : Nat) : String := s!"{ns / 1000000}.{(ns / 100000) % 10}"

def pad (n : Nat) (s : String) : String := s ++ "".pushn ' ' (n - s.length)

def option (args : List String) (name : String) : Option String :=
  (args.find? (·.startsWith (name ++ "="))).map fun a => (a.drop (name.length + 1)).toString

def Outcome.word {us : Unknowns} {breaks : Core.Env Core.Run us.tys → Bool} :
    Outcome us breaks → String
  | .proved => "proved"
  | .noProof (.open ..) => "open"
  | .noProof (.gaveUp why) => s!"gave up: {why.text}"

def showNote (rule : String) (a : Settled) : String :=
  let source := match a.note.source with | .glance => "glance" | .kept => "kept" | .asked => "asked"
  s!"  {pad 28 a.q.move}{pad 44 rule} {pad 7 source}{pad 8 (Outcome.word a.how)} {ms a.note.nanoseconds} ms, {a.note.cost.rounds} rounds, {a.note.cost.picks.length} picks, {a.note.cost.parts} parts"

/-- The questions whose goal is `False`: of what is given and has no state, anything follows. -/
def premisesAlone (qs : List Questions.Question) : List Questions.Question :=
  (qs.foldl (init := ([] : List Questions.Question)) fun seen q =>
    if seen.any (fun s => s.move == q.move && s.rule.who == q.rule.who) then seen else
      { q with claim := .of fun _ => .bool false } :: seen).reverse

def vacuous (as : List Settled) : List String := as.filterMap fun a => match a.how with
  | .noProof (.open ..) => none
  | how => some s!"{a.q.move}: whether what is given has a state: {Outcome.word how}"

/-- An open answer, and what in it is not as it has to be: the move, played, has to break the rule. -/
def showIn (rule : String) (a : Unproved) : List String × List String := match a.how with
  | .open e h =>
    let said (what : String) (step : List (String × Trace.Json)) : List String :=
      s!"  {a.q.move}: {rule}: {what}" :: step.map fun (k, v) => s!"      {k} {v.text}"
    match shown a.q (small ⟨e, h⟩).1 with
    | .broken x => (said "open" (x.write _), [])
    | .noMessage x => (said "no message was found" (x.write _), [])
    | .wrong => ([], [s!"NOT BROKEN as it is played: {a.q.move}: {rule}"])
  | .gaveUp why => ([s!"  {a.q.move}: {rule}: {why.text}"], [])

/-- Runs one, and gives what was asked, what there is to say and what is not as foreseen. -/
def Suite.run (c : Crew) (premises : Bool) :
    Suite → IO (List (List Settled) × (RuleOf → String) × List String × List String)
  | .spec of breaks atStart rests => do
      let (judged, rounds) ← Keep.runPlan c (whole of)
      let name := fun (r : RuleOf) => (r.parts of).text
      let mut says := []
      let mut wrong := []
      let mut broken := []
      let mut started := []
      let mut resting := []
      for (r, j) in judged do
        match j with
        | .holds [] => pure ()
        | .holds restsOn =>
            let line := s!"{name r} rests on {", ".intercalate (restsOn.map name)}"
            resting := resting ++ [line]
            says := says ++ [s!"  {line}"]
        | .brokenAtStart =>
            broken := broken ++ [name r]
            started := started ++ [name r]
            says := says ++ [s!"  broken at the start: {name r}"]
        | .open a as =>
            broken := broken ++ [name r]
            for a in a :: as do
              let (told, bad) := showIn (name r) a
              says := says ++ told
              wrong := wrong ++ bad
      wrong := wrong ++ (breaks.filter (!broken.contains ·)).map ("NOT FOUND " ++ ·) ++
        (broken.filter (!breaks.contains ·)).map ("NOT FORESEEN " ++ ·)
      if started != atStart then wrong := wrong ++ [s!"NOT FORESEEN at the start: {started}"]
      if resting != rests then wrong := wrong ++ [s!"NOT FORESEEN: {resting}"]
      let alone ← if premises && breaks.isEmpty then Keep.answers c (premisesAlone (allOf of)) else pure []
      return (rounds ++ [alone], name, says, wrong ++ vacuous alone)
  | .small cases => do
      let as ← Keep.answers c (cases.map (·.question))
      let name := fun (r : RuleOf) => (r.target.parts "" []).text
      let mut says := []
      let mut wrong := []
      for (x, a) in cases.zip as do
        match a.how with
        | .proved => pure ()
        | how => says := says ++ [s!"  {x.name}: {Outcome.word how}"]
        let ok := match x.must, a.how with
          | .hold, .proved | .vacuous, .proved | .break, .noProof (.open ..) | .giveUp, .noProof (.gaveUp _) => true
          | _, _ => false
        if !ok then wrong := wrong ++ [s!"NOT FORESEEN {x.name}: {Outcome.word a.how}"]
      return ([as], name, says, wrong)

def main (args : List String) : IO UInt32 := do
  let words := args.filter fun a => !(["-v", "no-premises", "keep"].contains a || a.contains '=')
  let number := fun (name : String) (usual : Nat) => ((option args name).bind (·.toNat?)).elim usual id
  let texts ← match option args "texts" with
    | some path => fromText path
    | none => pure []
  Keep.withCrew (number "jobs" 4) (args.contains "keep") {} fun c => do
    let start ← IO.monoNanosNow
    let mut wrong := 0
    let mut asked := 0
    for (name, make) in texts ++ suites do
      if !(words.isEmpty || words.any fun w => (name.splitOn w).length > 1) then continue
      let t0 ← IO.monoNanosNow
      let (rounds, ruleName, says, bad) ← (make ()).run c (!args.contains "no-premises")
      let took := (← IO.monoNanosNow) - t0
      let all := rounds.flatten
      let new := all.countP (·.note.source == .asked)
      asked := asked + new
      if args.contains "-v" then
        for as in rounds do
          for a in as do IO.eprintln (showNote (ruleName a.q.rule) a)
          IO.eprintln "  --"
      for s in says do IO.println s
      IO.println s!"{name}: {all.length} questions, {new} asked, {all.countP (·.note.source == .kept)} known"
      IO.eprintln s!"{name}: {ms took} ms ({ms (all.map (·.note.nanoseconds)).sum} in all workers, {ms (all.map (·.note.waited)).sum} of it waiting for z3)"
      for b in bad do IO.println s!"  {b}"
      if !bad.isEmpty then wrong := wrong + 1
    IO.println s!"{asked} questions asked, {wrong} specs not as foreseen"
    IO.eprintln s!"{ms ((← IO.monoNanosNow) - start)} ms"
    return if wrong == 0 then 0 else 1

end EngineCheck.Prove
