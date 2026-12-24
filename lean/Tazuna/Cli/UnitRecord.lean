import Tazuna.Smt.Solver
import Tazuna.Trace.Line

/-! What the answer cache keeps of the questions about one kind of step, in one file under the unit's key. -/

namespace Tazuna.Cli

open Tazuna.Smt Tazuna.Trace

/-- What a deadline's two questions at a step have. -/
structure DeadlinePair (α : Type) where
  bound : α
  target : α
deriving DecidableEq

/-- Each question by what it asks, with what is known of its answer, `Entry` in the cache: none for one no run asked yet or whose answer
another run may not get. -/
structure UnitRecord (ε : Type) where
  /-- Every question of the unit about faults, in their order: the bound one, which names none, and each target's by its id. None until a
  run made them. -/
  faults : Option (List (Option String × Option ε))
  /-- By the deadline's name. -/
  deadlines : List (String × DeadlinePair (Option ε))
  /-- The question whether the step shows a behavior target, by the target's id. -/
  shows : Std.TreeMap String ε

namespace UnitRecord

/-- What is known before a kind is asked. -/
def empty {ε : Type} : UnitRecord ε := ⟨none, [], ∅⟩

instance {ε : Type} [DecidableEq ε] : BEq (UnitRecord ε) where
  beq a b := a.faults == b.faults && a.deadlines == b.deadlines && a.shows.toList == b.shows.toList

/-- What is known of the `i`th question about faults, which asks about the target with the id. -/
def fault? {ε : Type} (r : UnitRecord ε) (i : Nat) (id? : Option String) : Option ε := do
  let (id?', e) ← (← r.faults)[i]?
  if id?' = id? then e else none

def deadline {ε : Type} (r : UnitRecord ε) (name : String) : DeadlinePair (Option ε) := (r.deadlines.lookup name).elim ⟨none, none⟩ id

private def nat (n : Nat) : Wire := .num n

private def option {α : Type} (f : α → Wire) : Option α → Wire
  | none => .null
  | some x => f x

private def entry (e : Entry) : Wire := match e.answer with
  | .unsat => .arr [nat e.scripts, .str "unsat"]
  | .file k => .arr [nat e.scripts, .str k.key, .arr (k.back.toList.map nat), .arr (k.shows.map nat)]

/-- The record's text under the key, which it names in full: a file's name has room for a part of it. -/
def text (key : String) (r : UnitRecord Entry) : String :=
  (Wire.arr [.str key, option (fun fs => .arr (fs.map fun (n, e) => .arr [option .str n, option entry e])) r.faults,
    .arr (r.deadlines.map fun (n, d) => .arr [.str n, option entry d.bound, option entry d.target]),
    .arr (r.shows.toList.map fun (n, e) => .arr [.str n, entry e])]).print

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
  | .arr [n, .str "unsat"] => return ⟨← nat? n, .unsat⟩
  | .arr [n, .str key, .arr back, .arr shows] => return ⟨← nat? n, .file ⟨key, (← back.mapM nat?).toArray, ← shows.mapM nat?⟩⟩
  | _ => none

private def faults? : Wire → Option (List (Option String × Option Entry))
  | .arr fs => fs.mapM (pair? (option? Wire.str?) (option? entry?))
  | _ => none

private def deadline? : Wire → Option (String × DeadlinePair (Option Entry))
  | .arr [.str n, b, t] => return (n, ⟨← option? entry? b, ← option? entry? t⟩)
  | _ => none

/-- The record of the text, where it is the key's. -/
def read (key text : String) : Option (UnitRecord Entry) := do
  let .arr [.str key', fs, .arr ds, .arr ss] ← (Wire.parse text).toOption | none
  guard (key' = key)
  return ⟨← option? faults? fs, ← ds.mapM deadline?, .ofList (← ss.mapM (pair? Wire.str? entry?))⟩

private def sample : UnitRecord Entry :=
  ⟨some [(none, some ⟨1, .unsat⟩), (some "fault.x", some ⟨2, .file ⟨"ab", #[3, 1], [0, 2]⟩⟩), (some "y", none)],
    [("late", ⟨some Entry.folded, none⟩)], .ofList [("accepted.z", Entry.folded)]⟩

#guard read "k" (sample.text "k") == some sample
#guard read "k" (empty.text "k") == some empty
#guard (read "l" (sample.text "k")).isNone

def place (z3 : Z3) (key : String) : Dir.Place := (Dir.BuildFile.kind z3.digest (.of key)).place

/-- An answer with what the cache keeps of it. -/
abbrev Known : Type := Entry × Smt.Answer

/-- What the cache keeps of what is known. -/
def entries (r : UnitRecord Known) : UnitRecord Entry where
  faults := r.faults.map (·.map fun (n, k) => (n, k.map (·.1)))
  deadlines := r.deadlines.map fun (n, d) => (n, ⟨d.bound.map (·.1), d.target.map (·.1)⟩)
  shows := r.shows.map fun _ k => k.1

/-- The record's answers, without those whose files are gone. -/
def withAnswers (solver : Solver) (r : UnitRecord Entry) : IO (UnitRecord Known) := do
  let known (e : Entry) : IO (Option Known) := return (← solver.recall e).map (e, ·)
  let known? : Option Entry → IO (Option Known)
    | some e => known e
    | none => return none
  return { faults := ← r.faults.mapM (·.mapM fun (n, e) => return (n, ← known? e))
           deadlines := ← r.deadlines.mapM fun (n, d) => return (n, ⟨← known? d.bound, ← known? d.target⟩)
           shows := .ofList ((← r.shows.toList.mapM fun (n, e) => return (← known e).map (n, ·)).filterMap id) }

/-- What an earlier run left under the key. -/
def load (solver : Solver) (key : String) : IO (UnitRecord Known) := do
  let path := (place solver.z3 key).path
  unless ← path.pathExists do return .empty
  ((read key (← IO.FS.readFile path)).elim .empty id).withAnswers solver

end UnitRecord

end Tazuna.Cli
