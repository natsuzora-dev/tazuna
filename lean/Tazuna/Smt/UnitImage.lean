import Tazuna.Semantics.ServiceImage
import Tazuna.Semantics.Unit
import Tazuna.Smt.UnitLayout

/-! What a unit is made of, written so that no two units are written the same, and read off the whole program. -/

namespace Tazuna.Ir

open Tazuna.Trace CanonicalWire

instance : Image Written := .by_ (fun w => (w.maxItems, w.fields, w.machines)) fun a b h => by cases a; cases b; cases h; rfl

/-- The kind as it is written with `at_` in the place of its own command, query or subscription. A response's shape and a timer's machine
stay, as a service with one kind keeps them all. -/
def StepKind.imageAt {T : Program} {v : ServiceV T} (at_ : Nat → Nat) : StepKind v → CanonicalWire
  | .command i => node 0 [.num (at_ i.1)]
  | .query i => node 1 [.num (at_ i.1)]
  | .response i => node 2 [.num i.1]
  | .event i => node 3 [.num (at_ i.1)]
  | .clock => node 4 []
  | .timer i _ => node 5 [.num i.1]

abbrev StepKind.image {T : Program} {v : ServiceV T} (k : StepKind v) : CanonicalWire := k.imageAt id

theorem StepKind.image_inj {T : Program} {v : ServiceV T} {k k' : StepKind v} (h : k.image = k'.image) : k = k' := by
  cases k <;> cases k' <;> simp only [StepKind.imageAt, id, node_inj, List.cons.injEq, and_true, true_and, Nat.reduceEqDiff, false_and] at h
  case clock.clock => rfl
  all_goals
    have h := Fin.ext (Int.ofNat_inj.1 (num_inj h))
    subst h; rfl

end Tazuna.Ir

namespace Tazuna.Smt

open Tazuna.Ir Tazuna.Trace CanonicalWire

instance : Image Counts := .by_ (fun c => (c.rest, c.own)) fun a b h => by cases a; cases b; cases h; rfl

/-- All that prove's questions about one kind of step are made from: the part of the program its functions run, the service with that kind only,
and the room its collections have. -/
structure UnitValue where
  program : Program
  v : ServiceV program
  slots : Slots v
  kind : StepKind v

structure UnitParts where
  program : ProgramParts
  service : CanonicalWire
  counts : CanonicalWire
  written : CanonicalWire
  kind : CanonicalWire

def UnitValue.parts (x : UnitValue) : UnitParts :=
  ⟨x.program.parts, x.v.printed image, image x.slots.counts, image x.slots.written, x.kind.image⟩

/-- What is written of a unit determines it: its tables are the ones its declarations make, and none of its values holds a function. -/
structure UnitValue.Plain (x : UnitValue) : Prop where
  canonical : x.program.Canonical
  data : x.v.data.holdsFn x.program.toTypeTable = false
  declarations : Printed.Ground x.v.declarations
  machines : Printed.Ground x.v.machines

theorem UnitValue.parts_inj {x y : UnitValue} (hx : x.Plain) (hy : y.program.Canonical) (h : x.parts = y.parts) : x = y := by
  obtain ⟨P, v, ⟨c, w, _, _⟩, k⟩ := x
  obtain ⟨Q, v', ⟨c', w', _, _⟩, k'⟩ := y
  obtain ⟨h1, h2, h3, h4, h5⟩ := UnitParts.mk.inj h
  obtain rfl := Program.parts_inj hx.canonical hy h1
  obtain rfl := ServiceV.printed_inj (fun _ _ => Image.inj) hx.data hx.declarations hx.machines h2
  obtain rfl := Image.inj h3
  obtain rfl := Image.inj h4
  obtain rfl := StepKind.image_inj h5
  rfl

section
variable {T : Program} {K : Closed T} {v : ServiceV T}

def UnitValue.of (sl : Slots v) (k : StepKind v) (h : (v.only k).KeptBy K) : UnitValue :=
  ⟨K.program, (v.only k).cut h, sl.unit h, k.unit h⟩

/-- The kind as its unit writes it, where it is the first of its sort. -/
abbrev _root_.Tazuna.Ir.StepKind.unitImage (k : StepKind v) : CanonicalWire := k.imageAt fun _ => 0

theorem _root_.Tazuna.Ir.StepKind.image_unit (k : StepKind v) (h : (v.only k).KeptBy K) : (k.unit h).image = k.unitImage := by
  cases k <;> rfl

theorem _root_.Tazuna.Ir.StepKind.writes_unit (k : StepKind v) (h : (v.only k).KeptBy K) : (k.unit h).writes = k.writes := by
  cases k <;> rfl

/-- The unit's parts, read off the program and the marks: no cut is made for them. -/
def unitParts (sl : Slots v) (K : Marks T.code) (k : StepKind v) : UnitParts :=
  ⟨K.parts, (v.only k).ordered.printed fun _ => image (default : NodeRef), image sl.counts, image sl.written, k.unitImage⟩

theorem UnitValue.of_parts (sl : Slots v) (k : StepKind v) (h : (v.only k).KeptBy K) : (UnitValue.of sl k h).parts = unitParts sl K.toMarks k := by
  simp only [UnitValue.parts, UnitValue.of, Slots.unit, unitParts, ServiceV.printed_cut, StepKind.image_unit]
  congr 1
  rcases K with ⟨M, _, rfl⟩
  exact M.parts_eq

end

end Tazuna.Smt
