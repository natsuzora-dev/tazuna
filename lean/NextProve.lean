import Next.Check
import Next.Keep.Run
import Next.Prove.Rests
import Next.Prove.Show
import Next.Prove.Shown
import Next.Prove.Samples.Small
import Next.Prove.Samples.Stock
import Next.Prove.Samples.Refunds
import Next.Meaning.Samples.ToDo

/-! Asks z3 every question that the engine makes of the specs in `texts=<file>`, which
`next/gleam/dev/tries.gleam` writes, and of a few made by hand, and says where an answer is not the one
foreseen.

    next-prove texts=<file> [words] [jobs=4] [keep] [-v]

Times, and with `-v` each question, go to stderr: what goes to stdout is the same on every machine and with any
number of z3. Words pick specs by a part of their names. `keep` reads and leaves answers in `build/tazuna`. `large` shows each state as it was found, too. `no-premises` leaves out whether what is given has a state. `beside=3` puts three stocks beside each
question made by hand. -/

open Tazuna Tazuna.Prove Tazuna.Ask
open Tazuna.Keep (Crew Settled)
open Tazuna.Questions (RuleOf Who allOf)
open Tazuna.Meaning (Target)

inductive Suite where
  /-- the rules that have to break, those as it starts, and what the other rules have to rest on -/
  | spec (spec : Core.Spec) (breaks atStart rests : List String)
  /-- the moves and rules that have to be open, and those that the search is known not to settle -/
  | byHand (questions : List Question) (foreseen : List (String × String)) (tooHard : List (String × String) := [])

def tinyOnes : Suite :=
  let named := fun (m : Small.Must) =>
    (Small.cases.filter (·.must == m)).map fun c => (c.question.move, c.question.rule)
  .byHand (Small.cases.map (·.question)) (named .break) (named .giveUp)

def told : Target → String
  | .promise topic rule => s!"promise {topic}.{rule}"
  | .ensures command rule => s!"ensures {command}.{rule}"
  | .always rule => s!"always {rule}"
  | .deadline rule => s!"deadline {rule}"
  | .rowTooLate timer => s!"{timer} is too late"
  | .timeStands => "time can go on"

def ruleName (spec : Core.Spec) (r : RuleOf) : String :=
  let who := (Questions.everyone spec).find? (·.who == r.who)
  s!"{who.elim "nobody" (·.party.name)}: {told r.target}"

/-- The specs that `next/gleam/dev/tries.gleam` wrote, each on a line with the rules that have to break. -/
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

open Tazuna.Meaning in
/-- What a start breaks is refused by `Check`, so no text comes to this. -/
def alwaysATask : Suite :=
  let tasks := Core.Term.op (.tableSize .id ToDo.Task rfl) (Core.Term.args1 (ToDo.tasksOf .v0))
  let breaks := ["todo: always there_is_a_task"]
  .spec (atStart := breaks) (breaks := breaks) (rests := [])
    { ToDo.spec with services := [{ ToDo.service with
        data := ToDo.Data, event := ToDo.Event
        always := ⟨"there_is_a_task", .lt (.int 0) tasks⟩ :: ToDo.service.always }] }

def suites : List (String × (Unit → Suite)) := ("small", fun _ => tinyOnes) ::
  ("to_do: there is always a task", fun _ => alwaysATask) ::
  (({} : Stock.Spec) :: Stock.mistakes).map (fun s =>
    (s!"stock by hand: {s.name}", fun _ => .byHand (Stock.questions s) s.foreseen)) ++
  (({} : Refunds.Spec) :: Refunds.mistakes).map
    (fun s => (s!"refunds: {s.name}", fun _ => .byHand (Refunds.questions s) s.foreseen))

def ms (ns : Nat) : String := s!"{ns / 1000000}.{(ns / 100000) % 10}"

def pad (n : Nat) (s : String) : String := s ++ "".pushn ' ' (n - s.length)

def option (args : List String) (name : String) : Option String :=
  (args.find? (·.startsWith (name ++ "="))).map fun a => (a.drop (name.length + 1)).toString

def Outcome.word {us : Unknowns} {ps : List (Core.Term us.tys .bool)} {g : Core.Term us.tys .bool} :
    Outcome us ps g → String
  | .proved => "proved"
  | .open .. => "open"
  | .gaveUp why => s!"gave up: {why.text}"

def showNote (rule : String) (a : Settled) : String :=
  let source := match a.note.source with | .glance => "glance" | .kept => "kept" | .asked => "asked"
  s!"  {pad 28 a.q.move}{pad 44 rule} {pad 7 source}{pad 8 (Outcome.word a.how)} {ms a.note.nanoseconds} ms, {a.note.cost.rounds} rounds, {a.note.cost.picks.length} picks, {a.note.cost.parts} parts"

/-- The questions whose goal is `False`: of what is given and has no state, anything follows. -/
def premisesAlone (qs : List Questions.Question) : List Questions.Question :=
  (qs.foldl (init := ([] : List Questions.Question)) fun seen q =>
    if seen.any (fun s => s.move == q.move && s.rule.who == q.rule.who) then seen else
      { q with later := fun _ => .bool false } :: seen).reverse

def vacuous (as : List Settled) : List String := as.filterMap fun a => match a.how with
  | .open .. => none
  | how => some s!"{a.q.move}: whether what is given has a state: {Outcome.word how}"

/-- An open answer, and what in it is not as it has to be: the move, played, has to break the rule. -/
def showIn (spec : Core.Spec) (large : Bool) (rule : String) (a : Answered) : List String × List String := match a.how with
  | .open e _ => match a.shown spec with
    | none => ([], [s!"NOT SHOWN {a.q.move}: {rule}"])
    | some x =>
      let how := match a.q.cause with | .answers p => noMessage p | _ => "open"
      ((s!"  {a.q.move}: {rule}: {how}" :: (if large then (showState a.q.us e).map ("      was " ++ ·) else []) ++
        (x.state :: x.move.toList ++ x.does).map ("      " ++ ·.text)) ++
        (if x.missed.isEmpty then [] else [s!"      not done: {", ".intercalate x.missed}"]),
        if x.breaks then [] else [s!"NOT BROKEN as it is played: {a.q.move}: {rule}"])
  | .gaveUp why => ([s!"  {a.q.move}: {rule}: {why.text}"], [])
  | .proved => ([], [])

def showOpen (rule : String) (a : Answered) : List String := match a.how with
  | .open e h => s!"  {a.q.move}: {rule}: open" :: (showState a.q.us (small ⟨e, h⟩).1).map ("      " ++ ·)
  | .gaveUp why => [s!"  {a.q.move}: {rule}: {why.text}"]
  | .proved => []

/-- Runs one, and gives what was asked, what there is to say and what is not as foreseen. -/
def Suite.run (c : Crew) (premises large : Bool) (beside : Nat) :
    Suite → IO (List (List Settled) × (RuleOf → String) × List String × List String)
  | .spec of breaks atStart rests => do
      let (judged, rounds) ← Keep.runPlan c (whole of)
      let name := ruleName of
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
        | .open as =>
            broken := broken ++ [name r]
            for a in as do
              let (told, bad) := showIn of large (name r) a
              says := says ++ told
              wrong := wrong ++ bad
      wrong := wrong ++ (breaks.filter (!broken.contains ·)).map ("NOT FOUND " ++ ·) ++
        (broken.filter (!breaks.contains ·)).map ("NOT FORESEEN " ++ ·)
      if started != atStart then wrong := wrong ++ [s!"NOT FORESEEN at the start: {started}"]
      if resting != rests then wrong := wrong ++ [s!"NOT FORESEEN: {resting}"]
      let alone ← if premises && breaks.isEmpty then Keep.answers c (premisesAlone (allOf of)) else pure []
      return (rounds ++ [alone], name, says, wrong ++ vacuous alone)
  | .byHand qs foreseen tooHard => do
      let qs := qs.map fun q =>
        let q := Stock.beside q beside
        ({ cause := .command q.move, rule := ⟨.service 0, .always q.rule⟩, later := fun _ => q.goal
           basis := { us := q.us, given := .mk fun _ => q.premises.map fun p => ⟨none, fun _ => p⟩ } } : Questions.Question)
      let name := fun (r : RuleOf) => match r.target with | .always n => n | t => told t
      let as ← Keep.answers c qs
      let mut says := []
      let mut wrong := []
      for a in as do
        let named := (a.q.move, name a.q.rule)
        says := says ++ showOpen (name a.q.rule) a.toAnswered
        let ok := match a.how with
          | .proved => !foreseen.contains named
          | .open .. => foreseen.contains named
          | .gaveUp _ => tooHard.contains named
        if !ok then wrong := wrong ++ [s!"NOT FORESEEN {named.1}: {named.2}: {Outcome.word a.how}"]
      let alone ← if premises && tooHard.isEmpty then Keep.answers c (premisesAlone qs) else pure []
      return ([as, alone], name, says, wrong ++ vacuous alone)

def main (args : List String) : IO UInt32 := do
  let words := args.filter fun a => !(["-v", "no-premises", "keep", "large"].contains a || a.contains '=')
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
      let (rounds, ruleName, says, bad) ← (make ()).run c (!args.contains "no-premises") (args.contains "large") (number "beside" 0)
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
