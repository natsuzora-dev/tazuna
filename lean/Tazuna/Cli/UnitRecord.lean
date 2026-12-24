import Tazuna.Smt.Solver
import Tazuna.Trace.Line

/-! What the answer cache keeps of the questions about one kind of step, in one file under the unit's key. -/

namespace Tazuna.Cli

open Tazuna.Smt Tazuna.Trace

/-- Each question by what it asks, with what is known of its answer, `Entry` in the cache: none for one no run asked yet or whose answer
another run may not get. -/
structure UnitRecord (ε : Type) where
  /-- The questions about faults in their order: the bound one, which names none, and each target's by its id. -/
  faults : List (Option String × Option ε)
  /-- Each deadline's bound and target question, in the deadlines' order. -/
  deadlines : List (Option ε × Option ε)
  /-- The question whether the step shows a behavior target, by the target's id. -/
  shows : List (String × ε)
deriving DecidableEq

namespace UnitRecord

private def nat (n : Nat) : Wire := .num n

private def option {α : Type} (f : α → Wire) : Option α → Wire
  | none => .null
  | some x => f x

private def entry (e : Entry) : Wire := match e.kept with
  | none => nat e.scripts
  | some k => .arr [nat e.scripts, .str k.key, .arr (k.back.toList.map nat), .arr (k.shows.map nat)]

def text (r : UnitRecord Entry) : String :=
  (Wire.arr [.arr (r.faults.map fun (n, e) => .arr [option .str n, option entry e]),
    .arr (r.deadlines.map fun (b, t) => .arr [option entry b, option entry t]),
    .arr (r.shows.map fun (n, e) => .arr [.str n, entry e])]).print

private def nat? : Wire → Option Nat
  | .num n => n.toNat?
  | _ => none

private def option? {α : Type} (f : Wire → Option α) : Wire → Option (Option α)
  | .null => some none
  | w => some <$> f w

private def pair? {α β : Type} (f : Wire → Option α) (g : Wire → Option β) : Wire → Option (α × β)
  | .arr [a, b] => return (← f a, ← g b)
  | _ => none

private def entry? : Wire → Option Entry
  | .arr [n, .str key, .arr back, .arr shows] => return ⟨← nat? n, some ⟨key, (← back.mapM nat?).toArray, ← shows.mapM nat?⟩⟩
  | w => return ⟨← nat? w, none⟩

def read (text : String) : Option (UnitRecord Entry) := do
  let .arr [.arr fs, .arr ds, .arr ss] ← (Wire.parse text).toOption | none
  return ⟨← fs.mapM (pair? (option? Wire.str?) (option? entry?)), ← ds.mapM (pair? (option? entry?) (option? entry?)), ← ss.mapM (pair? Wire.str? entry?)⟩

private def sample : UnitRecord Entry :=
  ⟨[(none, some ⟨1, none⟩), (some "fault.x", some ⟨2, some ⟨"ab", #[3, 1], [0, 2]⟩⟩), (some "y", none)], [(some .folded, none)], [("accepted.z", .folded)]⟩

#guard read sample.text == some sample

def place (z3 : Z3) (key : String) : Dir.Place := (Dir.BuildFile.kind z3.digest (.of key)).place

/-- What is known before a kind is asked. -/
def empty {ε : Type} : UnitRecord ε := ⟨[], [], []⟩

/-- An answer with what the cache keeps of it. -/
abbrev Known : Type := Entry × Smt.Answer

/-- The record's answers, without those whose files are gone. -/
def withAnswers (solver : Solver) (r : UnitRecord Entry) : IO (UnitRecord Known) := do
  let known (e : Entry) : IO (Option Known) := return (← solver.recall e).map (e, ·)
  let known? : Option Entry → IO (Option Known)
    | some e => known e
    | none => return none
  return { faults := ← r.faults.mapM fun (n, e) => return (n, ← known? e)
           deadlines := ← r.deadlines.mapM fun (b, t) => return (← known? b, ← known? t)
           shows := (← r.shows.mapM fun (n, e) => return (← known e).map (n, ·)).filterMap id }

/-- The record that an earlier run left under the key. -/
def load (solver : Solver) (key : String) : IO (UnitRecord Entry) := do
  let path := (place solver.z3 key).path
  unless ← path.pathExists do return .empty
  return (read (← IO.FS.readFile path)).elim .empty id

end UnitRecord

end Tazuna.Cli
