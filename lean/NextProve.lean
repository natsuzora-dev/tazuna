import Next.Check
import Next.Prove.Run
import Next.Prove.Show
import Next.Prove.Samples.Small
import Next.Prove.Samples.Stock
import Next.Prove.Samples.Refunds
import Next.Questions.Rests
import Next.Questions.Word
import Next.Meaning.Samples.ToDo

/-! Asks z3 every question that the engine makes of the specs in `texts=<file>`, which
`next/gleam/dev/tries.gleam` writes, and of a few made by hand, and says where an answer is not the one
foreseen. It starts no process: z3 reads what this prints and this reads what z3 prints, and what it has to
say goes to the standard error.

    mkfifo p; z3 -in < p | next-prove > p

A question that was proved before, of the same formulas, is not asked again: most of a spec with a mistake in
it is the spec without. `-v` tells each question, `again` asks all of them, `no-premises` leaves out whether
the premises have a state, `all` takes the word of every other party, `rests` tells what the verdicts rest
on, `beside=3` puts three stocks beside each question, `=move: rule` asks just that; other words pick specs by
a part of their names. -/

open Tazuna Tazuna.Prove Tazuna.Ask
open Tazuna.Questions (askedOf wordsOf brokenStart restsOn Trust)
open Tazuna.Meaning (Target)

/-- What a question asks, as formulas: whatever it is called. -/
abbrev Key : Type := Array Tazuna.Smt.Node × List Nat

def keyOf (us : Unknowns) (formulas : List Tazuna.Smt.Exp) : Key :=
  let j := Tazuna.Smt.join (us.facts :: formulas)
  (j.graph.nodes, j.roots)

structure Suite where
  name : String
  questions : List (Question × Option Key)
  foreseen : List (String × String)
  /-- the rules broken as a service starts, and those foreseen -/
  atStart : List String × List String := ([], [])
  /-- what is foreseen is by rule, whatever the move -/
  byRule : Bool := false
  rests : List String := []
  /-- what the search is known not to settle -/
  tooHard : List (String × String) := []
  /-- whether to ask as well if the premises have a state -/
  premises : Bool := true

def byHand (qs : List Question) : List (Question × Option Key) := qs.map (·, none)

def small : Suite :=
  let named := fun (m : Small.Must) =>
    (Small.cases.filter (·.must == m)).map fun c => (c.question.move, c.question.rule)
  { name := "small", questions := byHand (Small.cases.map (·.question)), foreseen := named .break
    tooHard := named .giveUp, premises := false }

def told : Target → String
  | .promise topic rule => s!"promise {topic}.{rule}"
  | .ensures command rule => s!"ensures {command}.{rule}"
  | .always rule => s!"always {rule}"
  | .deadline rule => s!"deadline {rule}"
  | .rowTooLate timer => s!"{timer} is too late"
  | .timeStands => "time can go on"

def rule : String × Target → String := fun (who, what) => s!"{who}: {told what}"

def ofSpec (all : Bool) (name : String) (spec : Tazuna.Core.Spec) (breaks : List String)
    (atStart : List String := []) : Suite :=
  let services := List.finRange spec.services.length
  let trust := if all then Trust.all spec else Trust.near spec
  let made := fun who (q : Tazuna.Questions.Question) =>
    (({ move := s!"{who}, {q.move}", rule := rule (who, q.target), us := q.us, premises := q.premises, goal := q.goal } :
      Question), some (keyOf q.us (q.us.formula q.goal :: q.formulas.1)))
  { name := name
    questions := services.flatMap (fun i => (askedOf spec trust i).map (made spec.services[i].name)) ++
      (wordsOf spec).map (made "outside")
    foreseen := breaks.map ("", ·)
    atStart := (services.flatMap fun i => (brokenStart spec.services[i]).map fun x =>
      rule (spec.services[i].name, x), atStart)
    byRule := true
    rests := services.flatMap fun i => (restsOn spec trust i).map fun x => s!"{spec.services[i].name} on {rule x}"
    premises := breaks.isEmpty }

/-- The specs that `next/gleam/dev/tries.gleam` wrote, each on a line with the rules that have to break. -/
def fromText (all : Bool) (path : String) : IO (List (String × (Unit → Suite))) := do
  ((← IO.FS.readFile path).splitOn "\n").filter (!·.isEmpty) |>.mapM fun line => do
    let j ← IO.ofExcept (Lean.Json.parse line)
    let name ← IO.ofExcept (j.getObjValAs? String "name")
    let breaks ← IO.ofExcept (j.getObjValAs? (List String) "breaks")
    let p ← IO.ofExcept (j.getObjVal? "program" >>= Tazuna.Syntax.Program.ofJson)
    match Tazuna.Check.check p with
    | .ok spec => return (name, fun _ => ofSpec all name spec breaks)
    | .error fs => throw (IO.userError s!"{name}: {"\n".intercalate (fs.toList.map (·.show p))}")

open Tazuna.Meaning in
/-- What a start breaks is refused by `Check`, so no text comes to this. -/
def alwaysATask (all : Bool) : Suite :=
  let tasks := Core.Term.op (.tableSize .id ToDo.Task rfl) (Core.Term.args1 (ToDo.tasksOf .v0))
  let breaks := [rule ("todo", .always "there_is_a_task")]
  ofSpec all "to_do: there is always a task" (atStart := breaks) (breaks := breaks)
    { ToDo.spec with services := [{ ToDo.service with
        data := ToDo.Data, event := ToDo.Event
        always := ⟨"there_is_a_task", .lt (.int 0) tasks⟩ :: ToDo.service.always }] }

def suites (all : Bool) : List (String × (Unit → Suite)) := ("small", fun _ => small) ::
  ("to_do: there is always a task", fun _ => alwaysATask all) ::
  (({} : Stock.Spec) :: Stock.mistakes).map (fun s =>
    (s!"stock by hand: {s.name}", fun _ => { name := s!"stock by hand: {s.name}", questions := byHand (Stock.questions s), foreseen := s.foreseen })) ++
  (({} : Refunds.Spec) :: Refunds.mistakes).map
    (fun s => (s!"refunds: {s.name}", fun _ => { name := s!"refunds: {s.name}", questions := byHand (Refunds.questions s), foreseen := s.foreseen }))

/-- What z3 was busy with, in nanoseconds and bytes. -/
structure Spent where
  checks : Nat := 0
  models : Nat := 0
  settles : Nat := 0
  sent : Nat := 0
  script : Nat := 0

def ms (ns : Nat) : String := s!"{ns / 1000000}.{(ns / 100000) % 10}"

def pad (n : Nat) (s : String) : String := s ++ "".pushn ' ' (n - s.length)

def between (a b : Spent) : String :=
  s!"checks {ms (b.checks - a.checks)}, values {ms (b.models - a.models)}, last {ms (b.settles - a.settles)}"

def main (args : List String) : IO UInt32 := do
  let loud := args.contains "-v"
  let dump := args.contains "dump"
  let only := (args.filter (·.startsWith "=")).map fun a => (a.drop 1).toString
  let words := args.filter fun a =>
    !(["-v", "dump", "no-premises", "again", "all", "rests"].contains a || a.startsWith "=" || a.startsWith "beside=" || a.startsWith "texts=")
  let beside := match (args.find? (·.startsWith "beside=")).bind fun a => (a.drop 7).toString.toNat? with
    | some n => n
    | none => 0
  let input ← IO.getStdin
  let output ← IO.getStdout
  let spent ← IO.mkRef ({} : Spent)
  let sentAt ← IO.mkRef (0, "")
  let z : Solver := {
    send := fun s => do
      if dump then IO.eprint s
      spent.modify fun p => { p with sent := p.sent + s.utf8ByteSize }
      output.putStr s
      output.flush
      sentAt.set (← IO.monoNanosNow, s)
    line := do
      let l ← input.getLine
      if dump then IO.eprint s!"; {l}"
      if l.startsWith "tazuna" then
        let (t0, s) ← sentAt.get
        let d := (← IO.monoNanosNow) - t0
        spent.modify fun p =>
          if s.startsWith "(reset)" then
            { p with settles := p.settles + d, script := max p.script s.utf8ByteSize }
          else if s.startsWith "(get-value" then { p with models := p.models + d }
          else { p with checks := p.checks + d }
      return l }
  let mut wrong := 0
  let start ← IO.monoNanosNow
  let mut asked := 0
  let mut known : Std.HashSet (Array Tazuna.Smt.Node × List Nat) := {}
  let all := args.contains "all"
  let texts ← match args.find? (·.startsWith "texts=") with
    | some a => fromText all (a.drop 6).toString
    | none => pure []
  for (name, make) in texts ++ suites all do
    if !(words.isEmpty || words.any fun w => (name.splitOn w).length > 1) then continue
    let t0 ← IO.monoNanosNow
    let s := make ()
    let before ← spent.get
    let mut openAt : List (String × String) := []
    let mut gave : List String := []
    let mut worst := 0
    let mut again := 0
    if args.contains "rests" then for r in s.rests do IO.eprintln s!"  {r}"
    let ask : (q : Question) → IO (Outcome q.us q.premises q.goal × Nat) := fun q => do
      let c0 ← spent.get
      let q0 ← IO.monoNanosNow
      let (o, cost) ← z.run (prove {} q.us q.premises q.goal)
      let t := (← IO.monoNanosNow) - q0
      let c1 ← spent.get
      if loud then
        let how := match o with | .proved => "proved" | .open .. => "open" | .gaveUp _ => "GAVE UP"
        IO.eprintln s!"  {pad 9 q.move}{pad 40 q.rule} {pad 8 how} {ms t} ms ({between c0 c1}), {cost.rounds} rounds, {cost.picks} picks, {cost.parts} parts, sent {(c1.sent - c0.sent) / 1024} KiB"
      return (o, t)
    for (q, key) in s.questions do
      let q := Stock.beside q beside
      if !only.isEmpty && !only.any (s!"{q.move}: {q.rule}".startsWith ·) then continue
      if let some k := key then
        if beside == 0 && !args.contains "again" && known.contains k then
          again := again + 1
          continue
      let (o, t) ← ask q
      worst := max worst t
      asked := asked + 1
      match o with
      | .proved => if let some k := key then known := known.insert k
      | .open e _ =>
          openAt := openAt ++ [(q.move, q.rule)]
          IO.eprintln s!"  {q.move}: {q.rule}: open"
          for l in showState q.us e do IO.eprintln s!"      {l}"
          if s.tooHard.contains (q.move, q.rule) then
            gave := gave ++ [s!"{q.move}: {q.rule}: it was open, not too hard"]
      | .gaveUp why =>
          if !s.tooHard.contains (q.move, q.rule) then gave := gave ++ [s!"{q.move}: {q.rule}: {why.text}"]
    -- What is given is the same for all questions of a move.
    if s.premises && !args.contains "no-premises" then
      let mut moves : List String := []
      for q in s.questions.map (Stock.beside ·.1 beside) do
        if moves.contains q.move then continue
        moves := q.move :: moves
        asked := asked + 1
        match (← ask q.premisesAlone).1 with
        | .open .. => pure ()
        | .proved => gave := gave ++ [s!"{q.move}: no state has what is given"]
        | .gaveUp why => gave := gave ++ [s!"{q.move}: whether a state has what is given: {why.text}"]
    let after ← spent.get
    IO.eprintln s!"{s.name}: {s.questions.length} questions, {again} of them asked before, {ms ((← IO.monoNanosNow) - t0)} ms ({between before after}), longest {ms worst} ms"
    for g in gave do IO.eprintln s!"  GAVE UP {g}"
    let found := (if s.byRule then openAt.map fun (_, r) => ("", r) else openAt).eraseDups
    let missing := s.foreseen.filter (!found.contains ·)
    let more := found.filter (!s.foreseen.contains ·)
    for (m, r) in missing do IO.eprintln s!"  NOT FOUND {m}: {r}"
    for (m, r) in more do IO.eprintln s!"  NOT FORESEEN {m}: {r}"
    for r in s.atStart.1 do IO.eprintln s!"  broken at the start: {r}"
    let starts := s.atStart.1 == s.atStart.2
    if !starts then IO.eprintln s!"  NOT FORESEEN at the start: {s.atStart.1}, foreseen {s.atStart.2}"
    if !gave.isEmpty || !missing.isEmpty || !more.isEmpty || !starts then wrong := wrong + 1
  IO.eprintln s!"{asked} questions in {ms ((← IO.monoNanosNow) - start)} ms, {wrong} specs not as foreseen"
  return if wrong == 0 then 0 else 1
