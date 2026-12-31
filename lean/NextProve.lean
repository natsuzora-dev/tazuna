import Next.Prove.Run
import Next.Prove.Show
import Next.Prove.Samples.Small
import Next.Prove.Samples.ToDo
import Next.Prove.Samples.Stock
import Next.Prove.Samples.Refunds

/-! Asks z3 every question of the sample services, right and with each mistake, and says where an
answer is not the one foreseen. It starts no process: z3 reads what this prints and this reads what z3
prints, and what it has to say goes to the standard error.

    mkfifo p; z3 -in < p | next-prove > p

`-v` tells each question, `no-premises` leaves out whether the premises have a
state, `beside=3` puts three stocks beside each question, `=move: rule` asks just that; other words pick
services by a part of their names. -/

open Tazuna.Prove Tazuna.Ask

structure Suite where
  name : String
  questions : List Question
  foreseen : List (String × String)
  /-- what the search is known not to settle -/
  tooHard : List (String × String) := []
  /-- whether to ask as well if the premises have a state -/
  premises : Bool := true

def small : Suite :=
  let named := fun (m : Small.Must) =>
    (Small.cases.filter (·.must == m)).map fun c => (c.question.move, c.question.rule)
  { name := "small", questions := Small.cases.map (·.question), foreseen := named .break
    tooHard := named .giveUp, premises := false }

def suites : List Suite := small ::
  (({} : ToDo.Spec) :: ToDo.mistakes).map (fun s =>
    { name := s!"to_do: {s.name}", questions := ToDo.questions s, foreseen := s.foreseen }) ++
  (({} : Stock.Spec) :: Stock.mistakes).map (fun s =>
    { name := s!"stock: {s.name}", questions := Stock.questions s, foreseen := s.foreseen }) ++
  (({} : Refunds.Spec) :: Refunds.mistakes).map
    (fun s => { name := s!"refunds: {s.name}", questions := Refunds.questions s, foreseen := s.foreseen })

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
    !(["-v", "dump", "no-premises"].contains a || a.startsWith "=" || a.startsWith "beside=")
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
  for s in suites do
    if !(words.isEmpty || words.any fun w => (s.name.splitOn w).length > 1) then continue
    let t0 ← IO.monoNanosNow
    let before ← spent.get
    let mut openAt : List (String × String) := []
    let mut gave : List String := []
    let mut worst := 0
    let ask := fun (q : Question) => do
      let c0 ← spent.get
      let q0 ← IO.monoNanosNow
      let (o, cost) ← z.run (prove {} q.us q.premises q.goal)
      let t := (← IO.monoNanosNow) - q0
      let c1 ← spent.get
      if loud then
        let how := match o with | .proved => "proved" | .open .. => "open" | .gaveUp _ => "GAVE UP"
        IO.eprintln s!"  {pad 9 q.move}{pad 40 q.rule} {pad 8 how} {ms t} ms ({between c0 c1}), {cost.rounds} rounds, {cost.picks} picks, {cost.parts} parts, sent {(c1.sent - c0.sent) / 1024} KiB"
      return (o, t)
    for q in s.questions.map (Stock.beside · beside) do
      if !only.isEmpty && !only.any (s!"{q.move}: {q.rule}".startsWith ·) then continue
      let (o, t) ← ask q
      worst := max worst t
      asked := asked + 1
      match o with
      | .proved => pure ()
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
      for q in s.questions.map (Stock.beside · beside) do
        if moves.contains q.move then continue
        moves := q.move :: moves
        asked := asked + 1
        match (← ask q.premisesAlone).1 with
        | .open .. => pure ()
        | .proved => gave := gave ++ [s!"{q.move}: no state has what is given"]
        | .gaveUp why => gave := gave ++ [s!"{q.move}: whether a state has what is given: {why.text}"]
    let after ← spent.get
    IO.eprintln s!"{s.name}: {s.questions.length} questions, {ms ((← IO.monoNanosNow) - t0)} ms ({between before after}), longest {ms worst} ms"
    for g in gave do IO.eprintln s!"  GAVE UP {g}"
    for (m, r) in s.foreseen do
      if !openAt.contains (m, r) then IO.eprintln s!"  NOT FOUND {m}: {r}"
    for (m, r) in openAt do
      if !s.foreseen.contains (m, r) then IO.eprintln s!"  NOT FORESEEN {m}: {r}"
    if !gave.isEmpty || s.foreseen.any (!openAt.contains ·) || openAt.any (!s.foreseen.contains ·) then
      wrong := wrong + 1
  IO.eprintln s!"{asked} questions in {ms ((← IO.monoNanosNow) - start)} ms, {wrong} services not as foreseen"
  return if wrong == 0 then 0 else 1
