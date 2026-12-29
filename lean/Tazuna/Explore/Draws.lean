import Tazuna.Explore.Random
import Tazuna.Explore.Leaves
import Tazuna.Semantics.BehaviorTarget

/-! How a value of an input is drawn: one that the state holds, or one made part by part, a variant and then
its fields, a collection's length and then its items. Each step draws evenly, so a field that can take many values takes nothing
from the others, and no list of all combinations is made. -/

namespace Tazuna.Explore

variable {T : Ir.Program}

open Tazuna.Ir Tazuna.Ir.Step

/-- What the fields of an input take at a state, by type. -/
structure ValuesAt (T : Program) where
  /-- What the state holds, whole and in parts. -/
  held : List (Part T)
  ints : Gen Int
  strs : Gen Str
  dates : Gen Int
  durations : Gen Int
  ids : Gen IdV
  /-- For an instant and for a clock line, which goes to those from the present on. -/
  times : Thunk (List Int)
  /-- The most items of a collection. -/
  items : Nat

/-- A tuple whose `k`-th value is one of `f t _`. -/
def tupleGen {D : Dsl → List Ty → Carrier} : (ts : List Ty) → ((t : Ty) → t ∈ ts → Gen (Ty.semWith D T t).1) →
    Gen (Ty.semsWith D T ts).1
  | [], _ => some (return ())
  | _ :: ts, f => (f _ List.mem_cons_self).pair (·, ·) (tupleGen ts fun t h => f t (List.mem_cons_of_mem _ h))

/-- The variants `vs`, each with its fields drawn by `f v`. -/
def altGens {D : Dsl → List Ty → Carrier} : (vs : List (Alt Ty)) →
    ((v : Fin vs.length) → Gen (Ty.semsWith D T (vs.get v).tys).1) → List (Gen (Ty.semAltsWith D T vs).1)
  | [], _ => []
  | _ :: vs, f => (f ⟨0, by simp⟩).map .inl :: (altGens vs fun v => f v.succ).map (·.map .inr)

/-- A value of the type whose outermost constructor `keep` keeps: as often one the state holds as one made. An input often
has to name something of the state exactly, several fields at once. -/
def gen (d : ValuesAt T) (t : Ty) (keep : Option String → Bool := fun _ => true) : Gen (t.den0 T) :=
  .among [.oneOf ((heldOf d.held t).filter fun x => keep (variantOf t x)).toArray, match t with
    | .int => d.ints
    | .str => d.strs
    | .bool => .oneOf (#[true, false].filter fun b => keep (variantOf (T := T) .bool b))
    | .point .ms => .oneOf d.times.get.toArray
    | .point .day => d.dates
    | .span => d.durations
    | .id => d.ids
    | .list t | .bag t => (gen d t).list d.items
    | .table k v => ((gen d k).pair (·, ·) (gen d v)).list d.items |>.map fun entries =>
      entries.foldl (init := (⟨[], by simp [KeysUnique]⟩ : (Ty.table k v).den0 T)) fun z e =>
        if h : KeysUnique (Ty.semWith Dsl.base T k).2 (z.1 ++ [e]) then ⟨z.1 ++ [e], h⟩ else z
    | .tuple ts => tupleGen ts fun t _ => gen d t
    | .adt i args =>
      let alts := TypeDecl.altsAt T i args
      (Gen.among (altGens alts fun a =>
        if keep (variantName alts a) then tupleGen _ fun t _ => gen d t else none)).map Adt.ofAlts
    | .fn .. | .param _ | .dsl .. => none]
termination_by t.size T

end Tazuna.Explore
