import Tazuna.Cli.Service
import Tazuna.Smt.Dead
import Tazuna.Smt.UnitImage
import Tazuna.Smt.UnitSafe

/-! prove asks about each kind of step over the service that has only that kind, which runs a part of the program. What such a unit's steps do,
the service's do, and what a unit is asked is worked out from what it is made of alone. -/

namespace Tazuna.Cli

open Tazuna.Ir Tazuna.Smt

/-- What makes `x` the unit of a checked service. -/
structure _root_.Tazuna.Smt.UnitValue.Sound (x : UnitValue) : Prop where
  canonical : x.program.Canonical
  table : TableOk x.program.toTypeTable
  types : x.program.code.All (Ty.Ok x.program.toTypeTable true)
  checked : Checked x.v
  handles : ∀ h ∈ x.program.code.collect handlesC, h.declaredIn x.v.declared = true
  self : ∀ R, x.v.Self R
  tys : x.v.TysWithin (Ty.Ok x.program.toTypeTable true)
  caps : ∀ t, longestCap (reachCaps x.v) t ≤ x.counts.at t
  instances : ∀ m ∈ x.v.machines, x.counts.at (.bag m.key) ≤ x.counts.at m.table

structure StepUnit extends UnitValue where
  sound : toUnitValue.Sound

namespace StepUnit
variable (u : StepUnit)

/-- The unit as a spec of its own, checked. -/
def spec : CheckedSpec u.program (fun _ => True) where
  loaded := ⟨u.program.declarations.map (·, default), (List.map_map ..).trans (List.map_id _), u.sound.table, u.sound.types⟩
  spec := ⟨[u.v], []⟩
  placedServices _ _ := trivial
  placed := ⟨fun _ => ExprAt.placed_of_all (fun _ => trivial) _, fun _ => ⟨trivial, ExprAt.placed_of_all (fun _ => trivial) _⟩⟩
  checked _ hm := by cases List.mem_singleton.1 hm; exact u.sound.checked
  handles x hx := by
    show ([u.v].all _) = true
    rw [List.all_cons, List.all_nil, Bool.and_true]
    exact u.sound.handles x hx
  self R _ hm := by cases List.mem_singleton.1 hm; exact u.sound.self R
  ok _ hm := by cases List.mem_singleton.1 hm; exact u.sound.tys

theorem mem : u.v ∈ u.spec.spec.services := List.mem_singleton_self _

instance : Runnable u.v := u.spec.runnable u.mem

def slots : Slots u.v := ⟨u.counts, u.written, u.sound.caps, u.sound.instances⟩

/-- Units made of the same parts are one unit, whatever programs they were cut from. -/
theorem parts_inj {u u' : StepUnit} (h : u.parts = u'.parts) : u = u' := by
  obtain ⟨x, hx⟩ := u
  obtain ⟨y, hy⟩ := u'
  obtain rfl := UnitValue.parts_inj ⟨hx.canonical, hx.checked.dataPlain, hx.checked.declarationsGround, hx.checked.machinesGround⟩ hy.canonical h
  rfl

/-- What a unit's steps are asked, worked out from the unit. -/
structure Asked where
  lf : LayoutFacts u.v
  L : Layout u.program
  L_eq : L = Layout.ofService lf u.slots
  senv : ServiceEnv L u.v lf
  coded : StateCoded L lf
  inp : SymInput lf senv.nT
  kind : inp.kind = u.kind
  asked : inp ∈ proveInputs u.v lf senv.nT (stateWidth u.v)
  step : {a // stepAsk L u.v senv u.sound.checked coded inp = a}
  qs : {p // questions L u.v senv u.sound.checked coded inp = p}
  /-- What the unit's deadlines encode to, in their order. -/
  codes : {xs : Array (Sigma fun d => DeadlineCode L d) // xs = senv.code.deadlines.toSigma.toArray}

/-- Check passed the service, so each of its functions has terms and none of the unit's lacks them. -/
def ask : Except String u.Asked :=
  let lf := LayoutFacts.ofService u.mem u.program.uses
  let L := Layout.ofService lf u.slots
  let gone := "a unit of a checked service does not encode"
  match ServiceEnv.of L u.v u.sound.checked.termTys lf with
  | .error _ => .error gone
  | .ok senv =>
    have coded := stateCoded_ofService u.sound.checked lf
    match h : (proveInputs u.v lf senv.nT (stateWidth u.v)).find? (fun i : SymInput lf senv.nT => decide (i.kind = u.kind)) with
    | none => .error gone
    | some inp =>
      let step := stepAsk L u.v senv u.sound.checked coded inp
      .ok { lf, L, L_eq := rfl, senv, coded, inp
            kind := by simpa using List.find?_some h
            asked := List.mem_of_find?_eq_some h
            step := ⟨step, rfl⟩, qs := ⟨questionsOf L u.v senv inp step, rfl⟩, codes := ⟨_, rfl⟩ }

namespace Asked
variable {u} (a : u.Asked)

abbrev Question : Type := Smt.Question a.L u.v a.lf a.senv.nT

theorem code_at (j : Nat) : (a.codes.1[j]?).map (·.1) = u.v.deadlines[j]? := by
  rw [a.codes.2, List.getElem?_toArray, ← List.getElem?_map]
  exact congrArg (·[j]?) (PerItem.toSigma_fst _)

theorem codes_size : a.codes.1.size = u.v.deadlines.length := by
  rw [a.codes.2, List.size_toArray, ← List.length_map (f := Sigma.fst)]
  exact congrArg List.length (PerItem.toSigma_fst _)

theorem code_ok (j : Fin a.codes.1.size) : a.codes.1[j].2.Ok a.senv.tab := by
  have h : a.codes.1[j] ∈ a.codes.1 := Array.getElem_mem j.2
  exact a.senv.ok.code.deadlines _ (List.mem_toArray.1 ((congrArg (a.codes.1[j] ∈ ·) a.codes.2).mp h))

/-- The questions about the unit's deadline at `j`. -/
def deadline (j : Fin a.codes.1.size) : DeadlineQuestions :=
  let x := a.codes.1[j]
  deadlineQuestions a.L u.sound.checked a.coded a.senv x.1 x.2 (a.code_ok j)
    a.inp a.step.1 a.step.2

theorem deadline_eq (j : Fin a.codes.1.size) : a.deadline j = deadlineQuestions a.L u.sound.checked a.coded a.senv a.codes.1[j].1 a.codes.1[j].2
    (a.code_ok j) a.inp _ rfl := deadlineQuestions_ask ..

end Asked

end StepUnit

section
variable {T : Program} {W : NodeRef → Prop} {c : CheckedSpec T W} (sv : Encoded c)

/-- The definitions that the steps of one kind run, with the types they name. -/
def Encoded.marks (k : StepKind sv.v) : Marks T.code := (sv.v.only k).marks c.loaded.within

def Encoded.runs (k : StepKind sv.v) : Closed T := (sv.marks k).cut

theorem Encoded.runs_kept (k : StepKind sv.v) : (sv.v.only k).KeptBy (sv.runs k) :=
  ServiceV.keptBy_marks c.loaded.within (ServiceV.only_tysWithin k (c.within sv.v sv.mem))

/-- The service with one kind of step only, over the part of the program its functions run. -/
def Encoded.unit (k : StepKind sv.v) : StepUnit where
  toUnitValue := .of sv.sl k (sv.runs_kept k)
  sound :=
    let c' := c.unit sv.mem k (sv.runs_kept k)
    have hm := List.mem_singleton_self _
    { canonical := (sv.runs k).canonical_program, table := c'.loaded.table, types := c'.loaded.ok, checked := c'.checked _ hm
      handles := fun h hh => List.all_eq_true.1 (c'.handles h hh) _ hm
      self := fun R => c'.self R _ hm, tys := c'.ok _ hm
      caps := (sv.sl.unit (sv.runs_kept k)).caps, instances := (sv.sl.unit (sv.runs_kept k)).instances }

/-- What the unit is made of, read off the whole program: no unit is made for it. -/
def Encoded.unitParts (k : StepKind sv.v) : UnitParts := Smt.unitParts sv.sl (sv.marks k) k

theorem Encoded.unit_parts (k : StepKind sv.v) : (sv.unit k).parts = sv.unitParts k := UnitValue.of_parts sv.sl k (sv.runs_kept k)

/-- The kinds of step prove asks about, in the order it asks: those that can change the state, but a response where a state holds
no pending request. -/
def Encoded.proveKinds : List (StepKind sv.v) := (proveInputs sv.v sv.lf sv.senv.nT (stateWidth sv.v)).map (·.kind)

theorem Encoded.proveKinds_writes {k : StepKind sv.v} (h : k ∈ sv.proveKinds) : k.writes = true := by
  obtain ⟨_, hm, rfl⟩ := List.mem_map.1 h
  exact (mem_proveInputs.1 hm).1.1

variable {sv} {k : StepKind sv.v} (a : (sv.unit k).Asked)

instance : Runnable (T := (sv.runs k).program) (sv.unit k).v := inferInstanceAs (Runnable (sv.unit k).toUnitValue.v)

theorem StepUnit.Asked.own : (⟨(sv.unit k).v, a.inp.kind⟩ : Sigma StepKind) = ⟨(sv.v.only k).cut (sv.runs_kept k), k.unit (sv.runs_kept k)⟩ :=
  congrArg (Sigma.mk _) a.kind

/-- What a bound question where unsatisfiable shows, or `F`. -/
abbrev StepUnit.Asked.BoundObligation {u : StepUnit} (a : u.Asked) (F : Prop) : Prop :=
  Smt.BoundObligation a.L u.v u.sound.checked a.senv a.coded F a.inp

theorem StepUnit.Asked.stays {A : State sv.v → Input sv.v → Prop} (h : a.BoundObligation False) :
    k.Safe sv.L.count sv.L.written A (StaysWithin sv.L.count sv.L.written) :=
  stays_of_unit (sv.runs_kept k) sv.chk (c.equivariant _ sv.mem) sv.L_eq a.own a.L_eq rfl rfl (stays_of_bound a.asked h)

theorem StepUnit.Asked.noFault {g : FaultTarget} {b : Prop}
    (hq : a.inp.kind.Safe a.L.count a.L.written (fun s x => StepFits a.L (sv.unit k).v s x ∨ b) (NoFault g)) :
    k.Safe sv.L.count sv.L.written (fun s x => StepFits sv.L sv.v s x ∨ b) (NoFault g) :=
  noFault_of_unit (sv.runs_kept k) sv.chk (c.equivariant _ sv.mem) sv.L_eq a.own a.L_eq rfl rfl (sv.unit k).spec (sv.unit k).mem hq

theorem StepUnit.Asked.unshown {g : BehaviorTarget} (hg : g.byQuery = false) {b : Prop}
    (hq : a.inp.kind.Safe a.L.count a.L.written (fun s x => StepFits a.L (sv.unit k).v s x ∨ b) (Unshown g)) :
    k.Safe sv.L.count sv.L.written (fun s x => StepFits sv.L sv.v s x ∨ b) (Unshown g) :=
  unshown_of_unit (sv.runs_kept k) sv.chk (c.equivariant _ sv.mem) sv.L_eq a.own a.L_eq rfl rfl (sv.unit k).spec (sv.unit k).mem hg hq

theorem StepUnit.Asked.keepsDeadline {j : Nat} {d : DeadlineV T Nat sv.v.data sv.v.event}
    {d' : DeadlineV (sv.unit k).program Nat (sv.unit k).v.data (sv.unit k).v.event}
    (hd : sv.v.deadlines[j]? = some d) (hd' : (sv.unit k).v.deadlines[j]? = some d') {b b' : Prop}
    (hq : a.inp.kind.Safe a.L.count a.L.written
      (fun s x => (StepFits a.L (sv.unit k).v s x ∨ b) ∧ (DeadlineStepFits a.L.count d' s x ∨ b')) (KeepsDeadline a.L.count d')) :
    k.Safe sv.L.count sv.L.written
      (fun s x => (StepFits sv.L sv.v s x ∨ b) ∧ (DeadlineStepFits sv.L.count d s x ∨ b')) (KeepsDeadline sv.L.count d) :=
  keepsDeadline_of_unit (sv.runs_kept k) sv.chk (c.equivariant _ sv.mem) sv.L_eq a.own a.L_eq rfl rfl (sv.unit k).spec (sv.unit k).mem hd hd' hq

theorem Encoded.deadlines_unit (k : StepKind sv.v) : (sv.unit k).v.deadlines.length = sv.v.deadlines.length :=
  (forall2_length (ServiceV.deadlines_unit _ (sv.runs_kept k) (c.equivariant _ sv.mem))).symm

end

end Tazuna.Cli
