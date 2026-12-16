import Tazuna.Smt.Wf
import Tazuna.Semantics.KeysInv
import Tazuna.Semantics.PerMachine
import Tazuna.Semantics.Checked

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

/-- The size of a service's layout table: the spec's declarations and the service's pending declaration. -/
abbrev _root_.Tazuna.Ir.TypeTable.layoutSize (T : TypeTable) : Nat := T.size + 1

/-- What the layout of the service `v` reads, built once per service (`LayoutFacts.ofService`): its request shapes
(`shapes_eq`) and its layout table (`table_eq`), the spec's declarations then the service's pending declaration at
index `T.size`; and the invariant the layout table needs, that the service's types and its shapes' fields and responses
are within the spec's table, so the layout table reads each of them as the spec's table does, and that the shapes'
fields are ground, as the pending declaration has no parameters. -/
structure LayoutFacts (v : ServiceV T) where
  shapes : List (PendingShape T v.event)
  shapes_eq : shapes = Ir.shapes v
  tys : ServiceOf.TysWithin (·.within T.size = true) (·.toSubscriptionDecl) v.toServiceOf
  shapesWithin : ∀ sh ∈ shapes, (∀ t ∈ sh.fields, t.within T.size = true) ∧
    (responseTy sh.result sh.rejection).within T.size = true
  shapesGround : ∀ sh ∈ shapes, ∀ t ∈ sh.fields, t.paramsBelow 0 = true
  table : TypeTable
  table_eq : table = T.push (pendingDecl v.name shapes (fun sh h => (shapesWithin sh h).1) shapesGround)

namespace LayoutFacts

/-- The layout facts of `v` from what its layout needs: its pending shapes, and the spec's table with their
declaration pushed. -/
def build {v : ServiceV T} (tys : ServiceOf.TysWithin (·.within T.size = true) (·.toSubscriptionDecl) v.toServiceOf)
    (hs : ∀ sh ∈ Ir.shapes v, (∀ t ∈ sh.fields, t.within T.size = true) ∧
      (responseTy sh.result sh.rejection).within T.size = true)
    (hg : ∀ sh ∈ Ir.shapes v, ∀ t ∈ sh.fields, t.paramsBelow 0 = true) : LayoutFacts v :=
  let shs := Ir.shapes v
  { shapes := shs, shapes_eq := rfl, tys, shapesWithin := hs, shapesGround := hg,
    table := T.push (pendingDecl v.name shs (fun sh h => (hs sh h).1) hg), table_eq := rfl }

/-- The service's pending declaration, the last of its layout table. -/
abbrev decl {v : ServiceV T} (lf : LayoutFacts v) : CheckedDecl T.size :=
  pendingDecl v.name lf.shapes (fun sh h => (lf.shapesWithin sh h).1) lf.shapesGround

theorem mem_shapes {v : ServiceV T} (lf : LayoutFacts v) {sh : PendingShape T v.event} (h : sh ∈ lf.shapes) :
    sh ∈ Ir.shapes v :=
  lf.shapes_eq ▸ h
variable {v : ServiceV T} (lf : LayoutFacts v)

/-- What holds of the spec's table with the service's pending declaration pushed holds of the layout table. -/
@[elab_as_elim] theorem ofPush {motive : TypeTable → Prop} (h : motive (T.push lf.decl)) : motive lf.table :=
  lf.table_eq ▸ h

/-- What holds of the layout table holds of the spec's table with the service's pending declaration pushed. -/
@[elab_as_elim] theorem toPush {motive : TypeTable → Prop} (h : motive lf.table) : motive (T.push lf.decl) :=
  lf.table_eq ▸ h

theorem Sorted_push {L : Layout} (t : Ty) (h : t.within T.size = true) (w : Val) :
    Sorted L lf.table t w ↔ Sorted L T t w :=
  lf.ofPush (Smt.Sorted_push lf.decl t h w)

theorem isStructureFree_push {t : Ty} (hw : t.within T.size = true) (h : Ty.isStructureFree T t = true) :
    Ty.isStructureFree lf.table t = true :=
  lf.ofPush (Ty.isStructureFree_push (d := lf.decl) hw h)

theorem isStructureFreess_push {vs : List (Alt Ty)} (h : ∀ v ∈ vs, ∀ f ∈ v.fields, f.ty.within T.size = true) :
    Ty.isStructureFreess lf.table vs = Ty.isStructureFreess T vs :=
  lf.ofPush (Ty.isStructureFreess_push lf.decl h)

theorem keyFields_push {fs : List Ty} (hw : ∀ t ∈ fs, t.within T.size = true)
    (h : Ty.sorteds T fs = true ∧ (Ty.tuple fs).isStructureFree T = true) :
    Ty.sorteds lf.table fs = true ∧ (Ty.tuple fs).isStructureFree lf.table = true :=
  lf.ofPush (Ty.keyFields_push (d := lf.decl) hw h)

theorem sorted_pull (t : Ty) (h : Ty.sorted lf.table t = true) : Ty.sorted T t = true :=
  Ty.sorted_pull lf.decl t (lf.toPush h)

include lf in
theorem pending_within {t : Ty} (ht : t ∈ pendingTys v) : t.within T.size = true := by
  obtain ⟨sh, hsh, ht⟩ := List.mem_flatMap.1 ht
  exact (lf.shapesWithin sh (lf.shapes_eq ▸ hsh)).1 t ht

include lf in
/-- Every state type is within the spec's table. -/
theorem within : ∀ t ∈ v.stateTys, t.within T.size = true := by
  intro t ht
  simp only [ServiceIn.stateTys, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at ht
  rcases ht with ((rfl | ⟨m, hm, rfl⟩) | ht) | rfl | rfl
  · exact lf.tys.data
  · have h := lf.tys.machines m hm
    exact Ty.within_table.2 h
  · exact lf.pending_within ht
  · exact lf.tys.event
  · exact lf.tys.caller

include lf in
/-- A machine's table is one of the service's state types, so within `T`. -/
theorem table_within {t : Ty} (ht : t ∈ v.machines.map (·.table)) :
    t.within T.size = true :=
  lf.within t (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ ht)))

include lf in
theorem command_within {x : CommandV T v.data v.event v.caller}
    (hx : x ∈ v.commands) : x.payload.within T.size = true := by
  obtain ⟨dcl, hd, he⟩ := List.mem_filterMap.1 hx
  have h := lf.tys.declarations dcl hd
  cases dcl <;> simp only [DeclaredV.command?, reduceCtorEq, Option.some.injEq] at he
  subst he; exact h.1

include lf in
theorem query_within {x : QueryV T v.data v.caller}
    (hx : x ∈ v.queries) : x.payload.within T.size = true := by
  obtain ⟨dcl, hd, he⟩ := List.mem_filterMap.1 hx
  have h := lf.tys.declarations dcl hd
  cases dcl <;> simp only [DeclaredV.query?, reduceCtorEq, Option.some.injEq] at he
  subst he; exact h.1

theorem fields_within : ∀ a ∈ pendingAlts 0 lf.shapes, ∀ f ∈ a.fields, f.ty.within T.size = true := by
  intro a ha f hf
  obtain ⟨sh, hsh, e⟩ := mem_pendingAlts ha
  rw [e] at hf
  simp only [Fields.positional, List.mem_map] at hf
  obtain ⟨t, ht, rfl⟩ := hf
  exact (lf.shapesWithin sh hsh).1 t ht

theorem structureFree_spec : Ty.isStructureFreess T (pendingAlts 0 lf.shapes) = true := by
  suffices ∀ (k : Nat) (shs : List (PendingShape T v.event)), Ty.isStructureFreess T (pendingAlts k shs) = true from
    this 0 _
  intro k shs; induction shs generalizing k with
  | nil => rfl
  | cons sh shs ih =>
    have h := sh.hStructureFree
    simp only [Ty.isStructureFree_tuple] at h
    simp [ih, pendingAlts, Fields.positional, Function.comp_def, h, Alt.tys]

theorem altsAt : TypeDecl.altsAt lf.table T.size [] = pendingAlts 0 lf.shapes := by
  rw [lf.table_eq, TypeDecl.altsAt_push_last, TypeDecl.alts_nil]
  simp [pendingDecl, pendingDeclOf]

include lf in
/-- Each field type of the layout's pending entry is one of the service's pending types. -/
theorem mem_pendingTys {a : Alt Ty} (ha : a ∈ TypeDecl.altsAt lf.table T.size []) {t : Ty} (ht : t ∈ a.tys) :
    t ∈ pendingTys v := by
  rw [lf.altsAt] at ha
  obtain ⟨sh, hsh, e⟩ := mem_pendingAlts_tys ha
  rw [e] at ht
  exact List.mem_flatMap.2 ⟨sh, lf.shapes_eq ▸ hsh, ht⟩

/-- The layout's pending entry type means the semantics' pending variants. -/
theorem sem_eq : (pendingEntry T).sem lf.table = Ty.semAltsWith (Dsl.val T) T (pendingAlts 0 lf.shapes) := by
  have hT := lf.structureFree_spec
  have hfold : Ty.semAltsWith Dsl.base lf.table (pendingAlts 0 lf.shapes) =
      Ty.semAltsWith Dsl.base T (pendingAlts 0 lf.shapes) := by
    rw [lf.table_eq]; exact congrFun (Ty.semAlg.foldAlts_push lf.decl lf.fields_within) Dsl.base
  have hT' : Ty.isStructureFreess lf.table (pendingAlts 0 lf.shapes) = true := by
    rw [lf.isStructureFreess_push lf.fields_within]; exact hT
  rw [Ty.sem, pendingEntry, Ty.semWith_adt, lf.altsAt,
    Ty.semAltsWith_isStructureFree (D := Dsl.val lf.table) (fun _ => rfl) _ hT', hfold,
    Ty.semAltsWith_isStructureFree (D := Dsl.val T) (fun _ => rfl) _ hT]

/-- A pending entry the layout reads, as the semantics' variants. -/
def entry (x : (pendingEntry T).den lf.table) : Ty.alts T (pendingAlts 0 lf.shapes) :=
  cast (congrArg (·.1) lf.sem_eq) x

/-- The semantics' variants as a pending entry the layout reads. -/
def unentry (x : Ty.alts T (pendingAlts 0 lf.shapes)) : (pendingEntry T).den lf.table :=
  cast (congrArg (·.1) lf.sem_eq).symm x

@[simp] theorem entry_unentry (x : Ty.alts T (pendingAlts 0 lf.shapes)) : lf.entry (lf.unentry x) = x := by
  simp [entry, unentry]

end LayoutFacts

structure SymState (L : Layout) (v : ServiceV T) where
  data : Term (L.sort v.data)
  now : Term .int
  fresh : Term .int
  nextId : Term .int
  pending : Term (L.sort (pendingTable T))
  machines : PerMachine (fun m => Term (L.sort m.table)) v.machines

def machineVars {L : Layout} {d e : Ty} : (ms : List (MachineV T d e)) → Nat → PerMachine (fun m => Term (L.sort m.table)) ms
  | [], _ => .nil
  | _ :: ms, k => .cons (.var k) (machineVars ms (k + 1))

def tableTerms {L : Layout} {d e : Ty} : {ms : List (MachineV T d e)} → PerMachine (fun m => Term (L.sort m.table)) ms →
    List (Σ s, Term s)
  | _, .nil => []
  | _, .cons x xs => ⟨_, x⟩ :: tableTerms xs

inductive StateField where
  | data | now | fresh | nextId | pending

enum_list StateField

def StateField.index (f : StateField) : Nat := f.ctorIdx

def StateField.ty (v : ServiceV T) : StateField → Ty
  | .data => v.data
  | .now | .fresh | .nextId => .int
  | .pending => pendingTable T

theorem StateField.index_lt (f : StateField) : f.index < StateField.all.length := by
  cases f <;> decide

theorem StateField.getElem?_index {α : Type} (g : StateField → α) (rest : List α) (f : StateField) :
    (StateField.all.map g ++ rest)[f.index]? = some (g f) := by
  cases f <;> rfl

theorem StateField.getElem?_rest {α : Type} (g : StateField → α) (rest : List α) (j : Nat) :
    (StateField.all.map g ++ rest)[StateField.all.length + j]? = rest[j]? := by
  rw [List.getElem?_append_right (by simp)]; simp

def SymState.vars {L : Layout} {v : ServiceV T} (b : Nat) : SymState L v :=
  ⟨.var (b + StateField.data.index), .var (b + StateField.now.index), .var (b + StateField.fresh.index),
    .var (b + StateField.nextId.index), .var (b + StateField.pending.index),
    machineVars (L := L) v.machines (b + StateField.all.length)⟩

def intOf : Val → Option Int
  | .int n => some n
  | _ => none

def natOf : Val → Option Nat
  | .int n => if 0 ≤ n then some n.toNat else none
  | _ => none

section
variable {v : ServiceV T}

/-- A value of the layout's pending table: each pending id with its entry. -/
abbrev PendingVal (lf : LayoutFacts v) : Type := (pendingTable T).den lf.table

def pendingList (lf : LayoutFacts v) (tbl : PendingVal lf) : List (Step.Pending T v.event) :=
  tbl.1.map fun (id, x) => pendingOf lf.shapes id (lf.entry x)

theorem pendingList_nodup (lf : LayoutFacts v) (tbl : PendingVal lf) :
    ((pendingList lf tbl).map (·.id)).Nodup := by
  obtain ⟨l, hu⟩ := tbl
  have e : (pendingList lf ⟨l, hu⟩).map (·.id) = l.map (·.1) := by
    simp only [pendingList, List.map_map]
    exact List.map_congr_left fun x _ => pendingOf_id lf.shapes x.1 _
  rw [e]
  refine List.pairwise_map.2 (hu.imp fun {a b} h e => ?_)
  have h1 : (@BEq.beq Nat _ a.1 b.1) = false := h.1
  exact Bool.false_ne_true (h1.symm.trans (beq_iff_eq.2 e))

end

section
variable (M : SolverModel) (L : Layout) {v : ServiceV T}

def decodePending (lf : LayoutFacts v) (w : Val) : Option (List (Step.Pending T v.event)) :=
  (decodeV (T := lf.table) L (pendingTable T) w).map (pendingList lf)

def wfPending (lf : LayoutFacts v) (x : Term (L.sort (pendingTable T))) : Option (Term .bool) := atomsT L .wf lf.table (pendingTable T) x

def PendingSorted (lf : LayoutFacts v) (w : Val) : Prop := Sorted L lf.table (pendingTable T) w

def embedPending {lf : LayoutFacts v} (tbl : PendingVal lf) : Option Val := embedV L (pendingTable T) tbl

def decodeMachines : (ms : List (MachineV T v.data v.event)) → PerMachine (fun m => Term (L.sort m.table)) ms →
    Option (Step.Machines ms)
  | [], .nil => some .nil
  | m :: _, .cons x xs => (decodeV (T := T) L m.table (x.denote M)).bind fun tbl =>
    (decodeMachines _ xs).map (.cons (instancesIn m (Ty.down (T := T) _ m.table_isStructureFree tbl)))

def atomsMachinesT (W : AtomCheck) {d e : Ty} : (ms : List (MachineV T d e)) → PerMachine (fun m => Term (L.sort m.table)) ms →
    Option (Term .bool)
  | [], .nil => some tt
  | m :: ms, .cons x xs => (atomsT L W T m.table x).bind fun c => (atomsMachinesT W ms xs).map (.and c ·)

def MachinesSorted : (ms : List (MachineV T v.data v.event)) → PerMachine (fun m => Term (L.sort m.table)) ms → Prop
  | [], .nil => True
  | m :: ms, .cons x xs => Sorted L T m.table (x.denote M) ∧ MachinesSorted ms xs

def embedMachines : {ms : List (MachineV T v.data v.event)} → Step.Machines ms → Option (List Val)
  | _, .nil => some []
  | m :: _, .cons insts sms =>
    (embedV (T := T) L m.table (Ty.up _ m.table_isStructureFree (m.tableOf insts))).bind fun w => (embedMachines sms).map (w :: ·)

def MachinesRel : (ms : List (MachineV T v.data v.event)) → PerMachine (fun m => Term (L.sort m.table)) ms →
    Step.Machines ms → Prop
  | [], .nil, .nil => True
  | m :: ms, .cons x xs, .cons insts sms =>
    (∃ tbl, RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tbl) (x.denote M) ∧ insts = instancesIn m tbl) ∧
      MachinesRel ms xs sms

def PendingRel (lf : LayoutFacts v) (w : Val) (ps : List (Step.Pending T v.event)) : Prop :=
  ∃ tbl : PendingVal lf, RelV L (pendingTable T) tbl w ∧ (pendingList lf tbl).Perm ps

structure StateRel (lf : LayoutFacts v) (S : SymState L v) (s : State v) : Prop where
  data : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree s.data) (S.data.denote M)
  now : S.now.denote M = .int s.now
  fresh : S.fresh.denote M = .int (Int.ofNat s.fresh)
  nextId : S.nextId.denote M = .int (Int.ofNat s.nextId)
  pending : PendingRel L lf (S.pending.denote M) s.pending
  machines : MachinesRel M L v.machines S.machines s.machines

/-- The state a model's values of the symbolic state make up, with the pending requests of `lf`'s shapes
and the instances in the canonical order; none where a pending wire id is not below the next
one, which a question asserts (`pendingBelowT`). -/
def SymState.decode (lf : LayoutFacts v) (S : SymState L v) : Option (State v) :=
  (decodeV (T := T) L v.data (S.data.denote M)).bind fun r =>
  (intOf (S.now.denote M)).bind fun now =>
  (natOf (S.fresh.denote M)).bind fun fresh =>
  (natOf (S.nextId.denote M)).bind fun nextId =>
  (decodeV (T := lf.table) L (pendingTable T) (S.pending.denote M)).bind fun tbl =>
  (decodeMachines M L v.machines S.machines).bind fun machines =>
  if h : ∀ p ∈ pendingList lf tbl, p.id < nextId then
    some { data := Ty.down (T := T) _ v.data_isStructureFree r, machines, pending := pendingList lf tbl, now, fresh, nextId,
           pending_lt := h, pending_nodup := pendingList_nodup lf tbl }
  else none

def SymState.wf (lf : LayoutFacts v) (S : SymState L v) : Option (Term .bool) :=
  (atomsT L .wf T v.data S.data).bind fun c => (wfPending L lf S.pending).bind fun cp =>
    (atomsMachinesT L .wf v.machines S.machines).map fun cm =>
    .and c (.and (.and (.le (.int 0) S.fresh) (.le (.int 0) S.nextId)) (.and cp cm))

def StateField.val (s : State v) (r p : Val) : StateField → Val
  | .data => r
  | .now => .int s.now
  | .fresh => .int (Int.ofNat s.fresh)
  | .nextId => .int (Int.ofNat s.nextId)
  | .pending => p

def embedState {lf : LayoutFacts v} (s : State v) (pv : PendingVal lf) : Option (List Val) :=
  (embedV (T := T) L v.data (Ty.up _ v.data_isStructureFree s.data)).bind fun r => (embedPending L pv).bind fun p =>
  (embedMachines L s.machines).map fun ms => StateField.all.map (StateField.val s r p) ++ ms

inductive SymInput (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (slots : Nat) where
  | command (i : Fin v.commands.length) (caller : Term (L.sort v.caller)) (payload : Term (L.sort (v.commands.get i).payload))
  | query (i : Fin v.queries.length) (caller : Term (L.sort v.caller)) (payload : Term (L.sort (v.queries.get i).payload))
  | response (k : Fin lf.shapes.length) (j : Fin slots) (to : Term .int)
      (value : Term (L.sort (responseTy lf.shapes[k].result lf.shapes[k].rejection)))
  | unmatched (t : Ty) (to : Term .int) (value : Term (L.sort t))
  | event (i : Fin v.subscriptions.length) (value : Term (L.sort (v.subscriptions.get i).event))
  | clock (advance : Term .int)
  | timer (j : Fin v.machines.length) (key : Term (L.sort (v.machines.get j).key))

inductive StepKind where
  | command (rejection : Ty)
  | query (result : Ty)
  | response
  | unmatched
  | event
  | clock

def SymInput.stepKind {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {slots : Nat} : SymInput L v lf slots → StepKind
  | .command i .. => .command (v.commands.get i).rejection
  | .query i .. => .query (v.queries.get i).result
  | .response .. => .response
  | .unmatched .. => .unmatched
  | .event .. => .event
  | .clock .. | .timer .. => .clock

def decodeResponse (t : Ty) (to : Term .int) (value : Term (L.sort t)) : Option (Input v) :=
  if h : t.isStructureFree T = true then
    (natOf (to.denote M)).bind fun n => (decodeV (T := T) L t (value.denote M)).map fun x => .response n ⟨t, Ty.down _ h x⟩
  else none

def SymInput.decode {lf : LayoutFacts v} {n : Nat} (hc : v.caller.isStructureFree T = true) :
    SymInput L v lf n → Option (Input v)
  | .response k _ to value => decodeResponse M L (responseTy lf.shapes[k].result lf.shapes[k].rejection) to value
  | .unmatched t to value => decodeResponse M L t to value
  | .command i caller payload =>
    (decodeV (T := T) L v.caller (caller.denote M)).bind fun c =>
    (decodeV (T := T) L _ (payload.denote M)).map fun x => .command i (Ty.down _ hc c) (Ty.down _ (v.commands.get i).payload_isStructureFree x)
  | .query i caller payload =>
    (decodeV (T := T) L v.caller (caller.denote M)).bind fun c =>
    (decodeV (T := T) L _ (payload.denote M)).map fun x => .query i (Ty.down _ hc c) (Ty.down _ (v.queries.get i).payload_isStructureFree x)
  | .event i value => (decodeV (T := T) L _ (value.denote M)).map fun x => .event i (Ty.down _ (v.subscriptions.get i).event_isStructureFree x)
  | .clock advance => (natOf (advance.denote M)).map .clock
  | .timer j k => (decodeV (T := T) L (v.machines.get j).key (k.denote M)).map fun x =>
      .timer ⟨j, Ty.down (T := T) _ (v.machines.get j).key_isStructureFree x⟩

end

inductive PickKind (v : ServiceV T) where
  | command (i : Fin v.commands.length)
  | query (i : Fin v.queries.length)
  | response
  | event (i : Fin v.subscriptions.length)
  | clock
  | timer (j : Fin v.machines.length)
deriving DecidableEq, Hashable

section
variable {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}

def SymInput.kind : SymInput L v lf n → PickKind v
  | .command i _ _ => .command i
  | .query i _ _ => .query i
  | .response .. | .unmatched .. => .response
  | .event i _ => .event i
  | .clock _ => .clock
  | .timer j _ => .timer j

def _root_.Tazuna.Ir.Input.kind : Input v → PickKind v
  | .command i _ _ => .command i
  | .query i _ _ => .query i
  | .response .. => .response
  | .event i _ => .event i
  | .clock _ => .clock
  | .timer t => .timer t.machine

end

theorem intOf_eq {w : Val} {n : Int} (h : intOf w = some n) : w = .int n := by
  unfold intOf at h; split at h <;> cases h; rfl

theorem natOf_eq {w : Val} {n : Nat} (h : natOf w = some n) : w = .int (Int.ofNat n) := by
  unfold natOf at h
  split at h
  · rename_i m; split at h
    · rename_i h0; cases h; rw [Int.ofNat_eq_natCast, Int.toNat_of_nonneg h0]
    · cases h
  · cases h

section
variable {M : SolverModel} {L : Layout} {v : ServiceV T}

theorem decode_pending (lf : LayoutFacts v) {w : Val} {ps : List (Step.Pending T v.event)}
    (h : decodePending L lf w = some ps) : PendingRel L lf w ps := by
  obtain ⟨tbl, ht, rfl⟩ := map_some.1 h
  exact ⟨tbl, decode_rel _ _ _ ht, .refl _⟩

theorem decode_machines : (ms : List (MachineV T v.data v.event)) → (xs : PerMachine (fun m => Term (L.sort m.table)) ms) →
    {sms : Step.Machines ms} → decodeMachines M L ms xs = some sms → MachinesRel M L ms xs sms
  | [], .nil, _, h => by simp only [decodeMachines, Option.some.injEq] at h; subst h; trivial
  | m :: ms, .cons x xs, _, h => by
    obtain ⟨tbl, ht, h⟩ := bind_some.1 h
    obtain ⟨rest, hrest, rfl⟩ := map_some.1 h
    exact ⟨⟨Ty.down _ m.table_isStructureFree tbl, by rw [Ty.up_down]; exact decode_rel _ _ _ ht, rfl⟩,
      decode_machines ms xs hrest⟩

theorem decode_state {lf : LayoutFacts v} {S : SymState L v} {s : State v}
    (h : S.decode M L lf = some s) : StateRel M L lf S s := by
  obtain ⟨r, hdata, h⟩ := bind_some.1 h
  obtain ⟨now, hnow, h⟩ := bind_some.1 h
  obtain ⟨fr, hfr, h⟩ := bind_some.1 h
  obtain ⟨ni, hni, h⟩ := bind_some.1 h
  obtain ⟨tbl, htbl, h⟩ := bind_some.1 h
  obtain ⟨sms, hsms, h⟩ := bind_some.1 h
  split at h <;> cases h
  refine ⟨?_, intOf_eq hnow, natOf_eq hfr, natOf_eq hni, ⟨tbl, decode_rel _ _ _ htbl, .refl _⟩, decode_machines _ _ hsms⟩
  simpa [Ty.up_down] using decode_rel _ _ _ hdata

theorem embedMachines_length : {ms : List (MachineV T v.data v.event)} → (sms : Step.Machines ms) → (ws : List Val) →
    embedMachines L sms = some ws → ws.length = ms.length
  | _, .nil, _, h => by simp only [embedMachines, Option.some.injEq] at h; subst h; rfl
  | _ :: _, .cons _ sms, _, h => by
    simp only [embedMachines] at h
    obtain ⟨_, _, h⟩ := bind_some.1 h
    obtain ⟨ws', hws', rfl⟩ := map_some.1 h
    simp [embedMachines_length sms ws' hws']

theorem decode_embedMachines : {ms : List (MachineV T v.data v.event)} → (sms : Step.Machines ms) →
    (∀ sm ∈ sms.toSigma, InstancesOk sm.1 sm.2.1) → (xs : PerMachine (fun m => Term (L.sort m.table)) ms) → (ws : List Val) →
    embedMachines L sms = some ws → (tableTerms xs).map (·.2.denote M) = ws → decodeMachines M L ms xs = some sms
  | _, .nil, _, .nil, ws, h, _ => by
    simp only [embedMachines, Option.some.injEq] at h; subst h; rfl
  | m :: _, .cons insts sms, hok, .cons x xs, ws, h, hx => by
    simp only [embedMachines] at h
    obtain ⟨w, hw, h⟩ := bind_some.1 h
    obtain ⟨ws', hws', rfl⟩ := map_some.1 h
    simp only [tableTerms, List.map_cons, List.cons.injEq] at hx
    have hrest := decode_embedMachines sms (fun sm h => hok sm (by simp [h])) xs ws' hws' hx.2
    simp only [decodeMachines, hx.1, decode_embed _ _ _ hw, Option.bind_some, hrest, Option.map_some]
    rw [Ty.down_up, instancesOf_entries m insts (hok ⟨m, insts⟩ (by simp))]

theorem machineVars_denotes {L : Layout} {d e : Ty} (M : SolverModel) : (ms : List (MachineV T d e)) → (k : Nat) →
    (tableTerms (machineVars (L := L) ms k)).map (·.2.denote M) = (List.range ms.length).map fun j => M.vars (k + j)
  | [], _ => rfl
  | _ :: ms, k => by
    simp only [machineVars, tableTerms, List.map_cons, machineVars_denotes M ms (k + 1), List.length_cons, List.range_succ_eq_map, List.map_map, Nat.add_zero, Term.denote]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp]
    congr 1
    omega

theorem decode_embedState (b : Nat) {lf : LayoutFacts v} (s : State v)
    (pv : PendingVal lf) (hpv : pendingList lf pv = s.pending)
    (hok : ∀ sm ∈ s.machines.toSigma, InstancesOk sm.1 sm.2.1) (vals : List Val) (h : embedState L s pv = some vals)
    (hM : ∀ j (hj : j < vals.length), M.vars (b + j) = vals[j]) :
    (SymState.vars (v := v) b).decode M L lf = some s := by
  obtain ⟨r, hdata, h⟩ := bind_some.1 h
  obtain ⟨p, hp, h⟩ := bind_some.1 h
  obtain ⟨ws, hws, rfl⟩ := map_some.1 h
  have hM? : ∀ j, (StateField.all.map (StateField.val s r p) ++ ws)[j]? = some (M.vars (b + j)) ∨
      (StateField.all.map (StateField.val s r p) ++ ws)[j]? = none := fun j => by
    by_cases hj : j < (StateField.all.map (StateField.val s r p) ++ ws).length
    · exact .inl (by rw [List.getElem?_eq_getElem hj, hM j hj])
    · exact .inr (List.getElem?_eq_none (by omega))
  have hf : ∀ f : StateField, M.vars (b + f.index) = f.val s r p := fun f => by
    have := hM? f.index
    rw [StateField.getElem?_index] at this
    simpa [eq_comm] using this
  have hlen : ws.length = v.machines.length := embedMachines_length s.machines ws hws
  have hx : (tableTerms (machineVars (L := L) v.machines (b + StateField.all.length))).map (·.2.denote M) = ws := by
    rw [machineVars_denotes]
    apply List.ext_getElem (by simp [hlen])
    intro j h1 h2
    have := hM? (StateField.all.length + j)
    rw [StateField.getElem?_rest, List.getElem?_eq_getElem (by simpa using h2)] at this
    simp only [List.getElem_map, List.getElem_range, Nat.add_assoc]
    simpa [eq_comm] using this
  have hdm := decode_embedMachines (M := M) s.machines hok (machineVars v.machines (b + StateField.all.length)) ws hws hx
  simp only [SymState.decode, SymState.vars, Term.denote, hf, StateField.val, decode_embed _ _ _ hdata, Option.bind_some, intOf, natOf, Int.ofNat_eq_natCast, Int.natCast_nonneg, ite_true, Int.toNat_natCast, decode_embed _ _ _ hp, hdm, Ty.down_up]
  have hpv' : pendingList lf pv = s.pending := hpv
  simp only [hpv']
  exact dite_eq_left_of_eq_true (eq_true s.pending_lt)

theorem exists_pendingVal (lf : LayoutFacts v) : (ps : List (Step.Pending T v.event)) →
    (∀ p ∈ ps, AtShapes lf.shapes p) → (ps.map (·.id)).Nodup → ∃ pv : PendingVal lf, pendingList lf pv = ps := by
  intro ps hps hnd
  induction ps with
  | nil => exact ⟨⟨[], .nil⟩, rfl⟩
  | cons p ps ih =>
    obtain ⟨⟨tbl, hu⟩, htbl⟩ := ih (fun q hq => hps q (by simp [hq])) (List.nodup_cons.1 hnd).2
    obtain ⟨x, hx⟩ := hps p (by simp)
    refine ⟨⟨(p.id, lf.unentry x) :: tbl, List.Pairwise.cons ?_ hu⟩, ?_⟩
    · intro b hb
      have hq : pendingOf lf.shapes b.1 (lf.entry b.2) ∈ ps := by
        rw [← htbl]; exact List.mem_map_of_mem (f := fun x => pendingOf lf.shapes x.1 (lf.entry x.2)) hb
      have hne : (p.id : Nat) ≠ b.1 := fun e =>
        (List.nodup_cons.1 hnd).1 (List.mem_map.2 ⟨_, hq, (pendingOf_id lf.shapes b.1 _).trans e.symm⟩)
      constructor
      · show (@BEq.beq Nat _ p.id b.1) = false
        exact Bool.eq_false_iff.2 fun h => hne (beq_iff_eq.1 h)
      · show (@BEq.beq Nat _ b.1 p.id) = false
        exact Bool.eq_false_iff.2 fun h => hne (beq_iff_eq.1 h).symm
    · simp only [pendingList, List.map_cons, LayoutFacts.entry_unentry] at htbl ⊢
      rw [hx, htbl]

theorem decode_reachable (b : Nat) (lf : LayoutFacts v) {S : List (AnySite T)} (s : State v) (hinv : Step.PendingInv S s)
    (hkeys : Step.KeysOk s) :
    ∃ pv : PendingVal lf, pendingList lf pv = s.pending ∧ ∀ vals, embedState L s pv = some vals →
      ∀ M : SolverModel, (∀ j (hj : j < vals.length), M.vars (b + j) = vals[j]) →
        (SymState.vars (v := v) b).decode M L lf = some s := by
  obtain ⟨pv, hpv⟩ := exists_pendingVal lf s.pending (lf.shapes_eq ▸ hinv.shaped) s.pending_nodup
  exact ⟨pv, hpv, fun vals h M hM =>
    decode_embedState b s pv hpv (fun sm h => (hkeys sm h).2.1) vals h hM⟩

theorem decode_run [Runnable v] (b : Nat) (lf : LayoutFacts v) {S : List (AnySite T)} (hP : SitesUnique S) (hv : v.Reach S)
    (hord : ∀ m ∈ v.machines, m.key.comparable T = true)
    (hidle : ∀ m ∈ v.machines, m.instances.fn (v.initial, ()) = []) (is : List (Input v)) :
    ∃ pv : PendingVal lf, pendingList lf pv = (run v (Step.State.init v) is).1.pending ∧
      ∀ vals, embedState L (run v (Step.State.init v) is).1 pv = some vals →
      ∀ M : SolverModel, (∀ j (hj : j < vals.length), M.vars (b + j) = vals[j]) →
        (SymState.vars (v := v) b).decode M L lf = some (run v (Step.State.init v) is).1 :=
  decode_reachable b lf _ (run_inv hP hv _ Step.init_inv is) (run_keys _ (Step.init_keys hord hidle) is)

theorem wfMachines_iff : (ms : List (MachineV T v.data v.event)) → (xs : PerMachine (fun m => Term (L.sort m.table)) ms) →
    {c : Term .bool} → atomsMachinesT L .wf ms xs = some c → MachinesSorted M L ms xs →
    (Holds M c ↔ (decodeMachines M L ms xs).isSome = true)
  | [], .nil, _, hc, _ => by
    simp only [atomsMachinesT, Option.some.injEq] at hc; subst hc
    simp [Holds, tt, Term.denote, Val.toBool, decodeMachines]
  | m :: ms, .cons x xs, _, hc, hs => by
    obtain ⟨c1, hc1, hc⟩ := bind_some.1 hc
    obtain ⟨c2, hc2, rfl⟩ := map_some.1 hc
    rw [holds_and, wf_iff _ _ _ hc1 hs.1, wfMachines_iff ms xs hc2 hs.2]
    simp only [decodeMachines]
    cases decodeV L m.table (x.denote M) <;> cases decodeMachines M L ms xs <;> simp

theorem wf_decode {lf : LayoutFacts v} {S : SymState L v} {c : Term .bool}
    (hc : S.wf L lf = some c)
    (hs : Sorted L T v.data (S.data.denote M)) (hp : PendingSorted L lf (S.pending.denote M))
    (hm : MachinesSorted M L v.machines S.machines)
    (hnow : ∃ n, S.now.denote M = .int n)
    (hfr : ∃ n, S.fresh.denote M = .int n) (hni : ∃ n, S.nextId.denote M = .int n)
    (hb : ∀ ps, decodePending L lf (S.pending.denote M) = some ps → ∀ n : Nat, S.nextId.denote M = .int n →
      ∀ p ∈ ps, p.id < n) :
    Holds M c ↔ (S.decode M L lf).isSome = true := by
  obtain ⟨cr, hcr, h⟩ := bind_some.1 hc
  obtain ⟨cp, hcp, h⟩ := bind_some.1 h
  obtain ⟨cm, hcm, rfl⟩ := map_some.1 h
  obtain ⟨now, hnow⟩ := hnow
  obtain ⟨fr, hfr⟩ := hfr
  obtain ⟨ni, hni⟩ := hni
  have hw := wf_iff (T := T) (M := M) v.data S.data cr hcr hs
  have hwp : Holds M cp ↔ (decodePending L lf (S.pending.denote M)).isSome = true := by
    rw [wf_iff (T := lf.table) _ _ _ hcp hp]; simp only [decodePending, Option.isSome_map]
  have hwm := wfMachines_iff v.machines S.machines hcm hm
  rw [holds_and, holds_and, holds_and, holds_and, hw, hwp, hwm]
  simp only [Holds, Term.denote, hfr, hni, Val.toInt, Val.toBool, decide_eq_true_eq]
  have hb' : ∀ ps, decodePending L lf (S.pending.denote M) = some ps → 0 ≤ ni → ∀ p ∈ ps, (p.id : Int) < ni :=
    fun ps h h0 p hp => by
      have := hb ps h ni.toNat (by rw [hni, Int.toNat_of_nonneg h0]) p hp
      omega
  simp only [SymState.decode, hnow, hfr, hni, intOf, natOf, Option.bind_some]
  rcases hpd : decodeV (T := lf.table) L (pendingTable T) (S.pending.denote M) with _ | tbl <;>
    cases decodeV L v.data (S.data.denote M) <;> cases decodeMachines M L v.machines S.machines <;>
    simp [decodePending, hpd]
  all_goals by_cases h1 : 0 ≤ fr <;> by_cases h2 : 0 ≤ ni <;> simp [h1, h2]
  all_goals intro p hp; exact hb' _ (by simp [decodePending, hpd]) h2 p hp

theorem sorted_of_decodePending (lf : LayoutFacts v) {w : Val} {ps : List (Step.Pending T v.event)}
    (h : decodePending L lf w = some ps) : PendingSorted L lf w := by
  obtain ⟨tbl, ht, -⟩ := map_some.1 h; exact decode_sorted _ _ tbl ht

theorem sorted_of_decodeMachines : (ms : List (MachineV T v.data v.event)) →
    (xs : PerMachine (fun m => Term (L.sort m.table)) ms) → {sms : Step.Machines ms} →
    decodeMachines M L ms xs = some sms → MachinesSorted M L ms xs
  | [], .nil, _, _ => trivial
  | _ :: ms, .cons _ xs, _, h => by
    obtain ⟨tbl, ht, h⟩ := bind_some.1 h
    obtain ⟨_, hrest, -⟩ := map_some.1 h
    exact ⟨decode_sorted _ _ tbl ht, sorted_of_decodeMachines ms xs hrest⟩

theorem wf_of_decodeState {lf : LayoutFacts v} {S : SymState L v} {c : Term .bool}
    (hc : S.wf L lf = some c) {s : State v} (h : S.decode M L lf = some s) : Holds M c := by
  have h' := h
  obtain ⟨r, hdata, h⟩ := bind_some.1 h
  obtain ⟨now, hnow, h⟩ := bind_some.1 h
  obtain ⟨fr, hfr, h⟩ := bind_some.1 h
  obtain ⟨ni, hni, h⟩ := bind_some.1 h
  obtain ⟨tbl, htbl, h⟩ := bind_some.1 h
  obtain ⟨sms, hsms, h⟩ := bind_some.1 h
  split at h
  case isFalse => cases h
  rename_i hlt
  cases h
  have hps : decodePending L lf (S.pending.denote M) = some (pendingList lf tbl) := by simp [decodePending, htbl]
  refine (wf_decode hc (decode_sorted _ _ r hdata) (sorted_of_decodePending lf hps)
    (sorted_of_decodeMachines _ _ hsms) ⟨now, intOf_eq hnow⟩ ⟨_, natOf_eq hfr⟩ ⟨_, natOf_eq hni⟩ ?_).2
    (by rw [h']; rfl)
  intro ps' hps' n hn p hp
  rw [hps] at hps'; cases hps'
  rw [natOf_eq hni] at hn
  have := hlt p hp
  have h' : (ni : Int) = n := Val.int.inj hn
  omega

theorem decode_query {lf : LayoutFacts v} {n : Nat} {hc : v.caller.isStructureFree T = true}
    {i : Fin v.queries.length} {sc : Term (L.sort v.caller)} {si : Term (L.sort (v.queries.get i).payload)} {x : Input v}
    (h : (SymInput.query (lf := lf) (slots := n) i sc si).decode M L hc = some x) :
    ∃ caller payload, x = .query i caller payload ∧ RelV (T := T) L v.caller (Ty.up _ hc caller) (sc.denote M) ∧
      RelV (T := T) L (v.queries.get i).payload (Ty.up _ (v.queries.get i).payload_isStructureFree payload) (si.denote M) := by
  obtain ⟨c, h1, h⟩ := bind_some.1 h
  obtain ⟨y, h2, rfl⟩ := map_some.1 h
  exact ⟨_, _, rfl, by simpa [Ty.up_down] using decode_rel _ _ _ h1, by simpa [Ty.up_down] using decode_rel _ _ _ h2⟩

theorem decode_command {lf : LayoutFacts v} {n : Nat} {hc : v.caller.isStructureFree T = true}
    {i : Fin v.commands.length} {sc : Term (L.sort v.caller)} {si : Term (L.sort (v.commands.get i).payload)} {x : Input v}
    (h : (SymInput.command (lf := lf) (slots := n) i sc si).decode M L hc = some x) :
    ∃ caller payload, x = .command i caller payload ∧ RelV (T := T) L v.caller (Ty.up _ hc caller) (sc.denote M) ∧
      RelV (T := T) L (v.commands.get i).payload (Ty.up _ (v.commands.get i).payload_isStructureFree payload) (si.denote M) := by
  obtain ⟨c, h1, h⟩ := bind_some.1 h
  obtain ⟨y, h2, rfl⟩ := map_some.1 h
  exact ⟨_, _, rfl, by simpa [Ty.up_down] using decode_rel _ _ _ h1, by simpa [Ty.up_down] using decode_rel _ _ _ h2⟩

theorem decode_event {lf : LayoutFacts v} {n : Nat} {hc : v.caller.isStructureFree T = true}
    {i : Fin v.subscriptions.length} {sv : Term (L.sort (v.subscriptions.get i).event)} {x : Input v}
    (h : (SymInput.event (lf := lf) (slots := n) i sv).decode M L hc = some x) :
    ∃ value, x = .event i value ∧ RelV (T := T) L (v.subscriptions.get i).event (Ty.up _ (v.subscriptions.get i).event_isStructureFree value) (sv.denote M) := by
  obtain ⟨y, h1, rfl⟩ := map_some.1 h
  exact ⟨_, rfl, by simpa [Ty.up_down] using decode_rel _ _ _ h1⟩

def TimerDen (M : SolverModel) (L : Layout) {d e : Ty} (ms : List (MachineV T d e)) :
    Option ((j : Fin ms.length) × Term (L.sort (ms.get j).key)) → Option (TimerAt ms) → Prop
  | none, none => True
  | some ⟨j, k⟩, some t => j = t.machine ∧
      RelV (T := T) L (ms.get t.machine).key (Ty.up _ (ms.get t.machine).key_isStructureFree t.key) (k.denote M)
  | _, _ => False

theorem decode_clock {lf : LayoutFacts v} {n : Nat} {hc : v.caller.isStructureFree T = true} {a : Term .int}
    {x : Input v} (h : (SymInput.clock (lf := lf) (slots := n) a).decode M L hc = some x) :
    ∃ advance : Nat, x = .clock advance ∧ a.denote M = .int (Int.ofNat advance) := by
  obtain ⟨k, h1, rfl⟩ := map_some.1 h
  exact ⟨k, rfl, natOf_eq h1⟩

theorem decode_timer {lf : LayoutFacts v} {n : Nat} {hc : v.caller.isStructureFree T = true}
    {j : Fin v.machines.length} {k : Term (L.sort (v.machines.get j).key)} {x : Input v}
    (h : (SymInput.timer (lf := lf) (slots := n) j k).decode M L hc = some x) :
    ∃ t, x = .timer t ∧ TimerDen M L v.machines (some ⟨j, k⟩) (some t) := by
  obtain ⟨y, h2, rfl⟩ := map_some.1 h
  exact ⟨_, rfl, rfl, by simpa [Ty.up_down] using decode_rel _ _ _ h2⟩

theorem decode_response {t : Ty} {toT : Term .int} {valT : Term (L.sort t)} {x : Input v} (h : decodeResponse M L t toT valT = some x) :
    ∃ (ht : t.isStructureFree T = true) (to : Nat) (value : t.den0 T), x = .response to ⟨t, value⟩ ∧
      toT.denote M = .int (Int.ofNat to) ∧ RelV (T := T) L t (Ty.up _ ht value) (valT.denote M) := by
  unfold decodeResponse at h
  split at h
  · rename_i ht
    obtain ⟨n, h1, h⟩ := bind_some.1 h
    obtain ⟨y, h2, rfl⟩ := map_some.1 h
    exact ⟨ht, n, _, rfl, natOf_eq h1, by simpa [Ty.up_down] using decode_rel _ _ _ h2⟩
  · cases h

end

section
variable (L : Layout) {v : ServiceV T}

def SymInput.wf {lf : LayoutFacts v} {n : Nat} : SymInput L v lf n → Option (Term .bool)
  | .command i caller payload => (atomsT L .wf T v.caller caller).bind fun c => (atomsT L .wf T (v.commands.get i).payload payload).map (andT c)
  | .query i caller payload => (atomsT L .wf T v.caller caller).bind fun c => (atomsT L .wf T (v.queries.get i).payload payload).map (andT c)
  | .response k _ to value => (atomsT L .wf T (responseTy lf.shapes[k].result lf.shapes[k].rejection) value).map (andT (.le (.int 0) to))
  | .unmatched t to value => (atomsT L .wf T t value).map (andT (.le (.int 0) to))
  | .event i value => atomsT L .wf T (v.subscriptions.get i).event value
  | .clock advance => some (.le (.int 0) advance)
  | .timer j k => atomsT L .wf T (v.machines.get j).key k

end

section
variable {M : SolverModel} {L : Layout} {v : ServiceV T}

theorem wfT_of_decodeV {t : Ty} {x : Term (L.sort t)} {c : Term .bool} {y : t.den T} (hc : atomsT L .wf T t x = some c)
    (h : decodeV L t (x.denote M) = some y) : Holds M c :=
  (wf_iff t x c hc (decode_sorted t _ y h)).2 (by rw [h]; rfl)

theorem natOf_holds {to : Term .int} {k : Nat} (h : natOf (to.denote M) = some k) : Holds M (.le (.int 0) to) := by
  simp [Holds, Term.denote, natOf_eq h, Val.toBool, Val.toInt]

theorem response_wf_of_decode {t : Ty} {to : Term .int} {value : Term (L.sort t)} {c : Term .bool} {x : Input v} (hc : (atomsT L .wf T t value).map (andT (.le (.int 0) to)) = some c)
    (h : decodeResponse M L t to value = some x) : Holds M c := by
  obtain ⟨cv, hcv, rfl⟩ := map_some.1 hc
  unfold decodeResponse at h
  split at h
  · obtain ⟨k, h1, h⟩ := bind_some.1 h
    obtain ⟨y, h2, -⟩ := map_some.1 h
    exact (holds_andT _ _).2 ⟨natOf_holds h1, wfT_of_decodeV hcv h2⟩
  · cases h

theorem SymInput.wf_of_decode {lf : LayoutFacts v} {n : Nat} {hc : v.caller.isStructureFree T = true}
    {inp : SymInput L v lf n} {c : Term .bool} (hw : inp.wf L = some c) {x : Input v} (h : inp.decode M L hc = some x) :
    Holds M c := by
  cases inp with
  | command i caller payload | query i caller payload =>
    obtain ⟨c1, hc1, hw⟩ := bind_some.1 hw
    obtain ⟨c2, hc2, rfl⟩ := map_some.1 hw
    obtain ⟨y1, h1, h⟩ := bind_some.1 h
    obtain ⟨y2, h2, -⟩ := map_some.1 h
    exact (holds_andT _ _).2 ⟨wfT_of_decodeV hc1 h1, wfT_of_decodeV hc2 h2⟩
  | response k j to value => exact response_wf_of_decode hw h
  | unmatched t to value => exact response_wf_of_decode hw h
  | event i value =>
    obtain ⟨y, h1, -⟩ := map_some.1 h
    exact wfT_of_decodeV hw h1
  | clock advance =>
    cases hw
    obtain ⟨k, h1, -⟩ := map_some.1 h
    exact natOf_holds h1
  | timer j k =>
    obtain ⟨y, h2, -⟩ := map_some.1 h
    exact wfT_of_decodeV hw h2

end

end Tazuna.Smt
