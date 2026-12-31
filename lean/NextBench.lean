import Next.Ask.Sample
import Next.Meaning.Samples.ToDo

/-! What running a spec costs. Each line is the mean of 100,000 bare evaluations, after a warm-up,
with the argument built once so only the evaluation is measured. The last lines say where the cost
of a handler goes: reading a field is a `case`, which builds the constructor's fields as a context
and then reads one of them.

The first lines are of a whole step of the to-do list, and of judging every rule after
it, by how many events the service has had: half added, half completed. -/

open Tazuna.Core Tazuna.Sample

def rowsOf (n : Nat) : List (Val × Val) :=
  (List.range n).map fun i =>
    (.id (.outside (Int.ofNat i)), .con 0 [.s ((Tazuna.Gleam.Str.of? s!"task {i}").elim default id), .con 0 [.n (1000 * Int.ofNat i)]])

def dataV (n : Nat) : Val := .con 0 [.tbl (rowsOf n)]
def addedV : Val := .con 0 [.id (.outside 99), .s str!"milk", .n 5000]
def applyArgs (n : Nat) : Val := .con 0 [dataV n, addedV]
def alwaysArgs (n : Nat) : Val := .con 0 [dataV n, .bag []]
def taskV : Val := .con 0 [.s str!"milk", .con 0 [.n 5000]]

def fieldT : Term [Task] .str := titleOf Term.v0

def insertT : Term [.table Idt Task, Idt, Task] (.table Idt Task) :=
  Term.op (.tableInsert Idt Task idSimple) (Term.args3 Term.v0 Term.v1 Term.v2)

@[noinline] def oneApply (x : Val) : Nat :=
  match run applyT (x, PUnit.unit) with
  | .con _ [t] => t.rows.length
  | _ => 0

@[noinline] def oneRule (x : Val) : Nat :=
  if (run noTitleIsEmpty (x, PUnit.unit)).toBool then 1 else 0

@[noinline] def oneInsert (t : Val) : Nat :=
  (run insertT (t, .id (.outside 99), taskV, PUnit.unit)).rows.length

@[noinline] def oneVar (x : Val) : Nat := (run (Term.v0 : Term [Task] Task) (x, PUnit.unit)).tagOf

@[noinline] def oneLit (x : Val) : Nat :=
  (run (.int 5 : Term [Task] .int) (x, PUnit.unit)).toInt.toNat

@[noinline] def oneField (x : Val) : Nat := (run fieldT (x, PUnit.unit)).toStr.1.length

@[noinline] def oneRaw (x : Val) : Nat :=
  match x with | .con _ (t :: _) => t.toStr.1.length | _ => 0

@[noinline] def oneCase3 (x : Val) : Nat :=
  (run (evTask (Term.v0 : Term [Ev] Ev)) (x, PUnit.unit)).tagOf

def loopOf (f : Val → Nat) : Nat → Val → Nat → Nat
  | 0, _, acc => acc
  | n + 1, x, acc => loopOf f n x (acc + f x)

def runs : Nat := 100000

def timed (name : String) (f : Val → Nat) (x : Val) : IO Unit := do
  let _ := loopOf f 2000 x 0
  let t0 ← IO.monoNanosNow
  let r := loopOf f runs x 0
  let t1 ← IO.monoNanosNow
  IO.println s!"{name}: {(t1 - t0) / runs} ns ({r})"

namespace Whole

open Tazuna.Meaning Tazuna.Meaning.ToDo

def adds : Act service := .command ⟨0, by decide⟩ (.con 0 [.con 0 [], .s str!"milk"])
def completes (step : Int) : Act service :=
  .command ⟨1, by decide⟩ (.con 0 [.con 0 [], .id (.made step str!"task")])

/-- A state after this many adds, each completed. -/
def past : Nat → View topics
  | 0 => start service 0
  | n + 1 =>
      let v := past n
      let w := after v (.own adds)
      after w (.own (completes v.step))

@[noinline] def oneStep (v : View topics) : Nat :=
  let w := after v (.own adds)
  (match w.data with | .con _ [t] => t.rows.length | _ => 0) + w.events.length

@[noinline] def oneJudged (v : View topics) : Nat := (broken service v (.own adds)).length

def loopOf (f : View topics → Nat) : Nat → View topics → Nat → Nat
  | 0, _, acc => acc
  | n + 1, v, acc => loopOf f n v (acc + f v)

def timed (name : String) (runs : Nat) (f : View topics → Nat) (v : View topics) : IO Unit := do
  let _ := loopOf f (runs / 10) v 0
  let t0 ← IO.monoNanosNow
  let r := loopOf f runs v 0
  let t1 ← IO.monoNanosNow
  IO.println s!"{name}: {(t1 - t0) / runs / 1000} us ({r})"

def main : IO Unit := do
  for n in [10, 100, 800] do
    let v := past (n / 2)
    IO.println s!"{v.events.length} events, {v.step} steps"
    timed s!"add, {n} events" 1000 oneStep v
    timed s!"add and every rule after it, {n} events" 100 oneJudged v

end Whole

def main : IO Unit := do
  Whole.main
  for k in [5, 50] do
    timed s!"apply on Added, {k} rows" oneApply (applyArgs k)
    timed s!"no_title_is_empty, {k} rows" oneRule (alwaysArgs k)
    timed s!"table.insert, {k} rows" oneInsert (.tbl (rowsOf k))
  timed "a variable" oneVar taskV
  timed "a literal" oneLit taskV
  timed "one field read, as a case" oneField taskV
  timed "the same field, read off the value" oneRaw taskV
  timed "a case on a type of three constructors" oneCase3 addedV
