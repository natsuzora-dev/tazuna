import Tazuna.Cli.Service
import Tazuna.Smt.UnitSafe

/-! The units of a checked service. -/

namespace Tazuna.Cli

open Tazuna.Ir Tazuna.Smt

variable {T : Program} {W : NodeRef → Prop} {c : CheckedSpec T W} (sv : CheckedService c)

namespace CheckedService

/-- The definitions that the steps of one kind run, with the types they name. -/
def marks (k : StepKind sv.v) : Marks T.code := (sv.v.only k).marks c.loaded.sound.within

theorem marks_kept (k : StepKind sv.v) : (sv.v.only k).KeptBy (sv.marks k).cut :=
  ServiceV.keptBy_marks c.loaded.sound.within (ServiceV.only_tysWithin k sv.sound.within)

def unit (k : StepKind sv.v) : StepUnit := .of c.loaded.sound sv.sound sv.sl k (sv.marks_kept k)

instance (k : StepKind sv.v) : Runnable ((sv.v.only k).cut (sv.marks_kept k)) := (sv.unit k).sound.runnable

/-- What the unit is made of, read off the whole program: no unit is made for it. -/
def unitParts (k : StepKind sv.v) : UnitParts := Smt.unitParts sv.sl (sv.marks k) k

theorem unit_parts (k : StepKind sv.v) : (sv.unit k).parts = sv.unitParts k := UnitValue.of_parts sv.sl k (sv.marks_kept k)

/-- The kinds of step prove asks about, in the order it asks: those that can change the state, but a response where a state holds
no pending request. -/
def proveKinds : List (StepKind sv.v) := (proveInputs sv.v sv.lf sv.senv.nT (stateWidth sv.v)).map (·.kind)

theorem proveKinds_writes {k : StepKind sv.v} (h : k ∈ sv.proveKinds) : k.writes = true := by
  obtain ⟨_, hm, rfl⟩ := List.mem_map.1 h
  exact (mem_proveInputs.1 hm).1.1

theorem deadlines_unit (k : StepKind sv.v) : (sv.unit k).v.deadlines.length = sv.v.deadlines.length :=
  (forall2_length (ServiceV.deadlines_unit _ (sv.marks_kept k) sv.sound.equivariant)).symm

end CheckedService

/-- What a bound question where unsatisfiable shows, or `F`. -/
abbrev _root_.Tazuna.Smt.StepUnit.Asked.BoundObligation {u : StepUnit} (a : u.Asked) (F : Prop) : Prop :=
  Smt.BoundObligation a.L u.v u.sound.checked a.senv a.coded F a.inp

end Tazuna.Cli
