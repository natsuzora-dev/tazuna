import Tazuna.Trace.Value
import Std.Data.HashMap

/-! Which id of the spec each name of the trace is. The two are one to one by construction: a name is
given once, to an id that has none. -/

namespace Tazuna.Verify

open Tazuna.Core Tazuna.Trace

/-- An id that the service made: the number of the step, and the label. -/
abbrev MadeId := Int × Gleam.Str

structure Names where
  ids : Std.HashMap String MadeId
  names : Std.HashMap MadeId String
  back : ∀ (name : String) (i : MadeId), ids[name]? = some i → names[i]? = some name

namespace Names

def none_ : Names := ⟨{}, {}, fun _ _ h => by simp at h⟩

/-- What the reader of a trace asks for. -/
def made (n : Names) (name : String) : Option Ident := n.ids[name]?.map fun i => .made i.1 i.2

theorem one_to_one (n : Names) {a b : String} {i : Ident} (ha : n.made a = some i) (hb : n.made b = some i) :
    a = b := by
  simp only [made, Option.map_eq_some_iff] at ha hb
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, h⟩ := hb
  have : y = x := by cases x; cases y; simpa using h
  subst this
  exact Option.some.inj ((n.back a _ hx).symm.trans (n.back b _ hy))

/-- Names that know what `n` knows. -/
abbrev More (n : Names) := { m : Names // Knows n.made m.made }

def More.refl (n : Names) : More n := ⟨n, fun _ _ h => h⟩

/-- `none` where the name or the id is taken. -/
def More.give {n : Names} (m : More n) (name : String) (i : MadeId) : Option (More n) :=
  if h : m.1.ids[name]? = none ∧ m.1.names[i]? = none then
    some ⟨⟨m.1.ids.insert name i, m.1.names.insert i name, fun a j hj => by
      rw [Std.HashMap.getElem?_insert] at hj ⊢
      split at hj
      · rename_i e
        simp only [Option.some.injEq] at hj
        subst hj
        simp only [beq_self_eq_true, ite_true]
        exact congrArg some (beq_iff_eq.1 e)
      · have hb := m.1.back a j hj
        split
        · rename_i e
          rw [beq_iff_eq.1 e, hb] at h
          cases h.2
        · exact hb⟩, fun a j hj => by
      have hj := m.2 a j hj
      simp only [made] at hj ⊢
      rw [Std.HashMap.getElem?_insert]
      split
      · rename_i e
        rw [← beq_iff_eq.1 e, h.1] at hj; cases hj
      · exact hj⟩
  else none

end Names

end Tazuna.Verify
