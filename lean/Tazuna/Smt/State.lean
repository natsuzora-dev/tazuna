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
  data : Tm (L.sort v.data)
  now : Tm .int
  fresh : Tm .int
  nextId : Tm .int
  pending : Tm (L.sort (pendingTable T))
  machines : PerMachine (fun m => Tm (L.sort m.table)) v.machines

def tableTerms {L : Layout} {d e : Ty} : {ms : List (MachineV T d e)} → PerMachine (fun m => Tm (L.sort m.table)) ms →
    List (Σ s, Tm s)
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

section
variable {L : Layout} {v : ServiceV T}
open TermTable

/-- Each of the state's terms names a node of `X`. -/
def SymState.Valid (X : TermTable) (S : SymState L v) : Prop :=
  S.data.Valid X ∧ S.now.Valid X ∧ S.fresh.Valid X ∧ S.nextId.Valid X ∧ S.pending.Valid X ∧
    ∀ p ∈ S.machines.toSigma, p.2.Valid X

theorem SymState.Valid.le {X X' : TermTable} {S : SymState L v} (h : S.Valid X) (hle : X.Le X') : S.Valid X' :=
  ⟨h.1.le hle, h.2.1.le hle, h.2.2.1.le hle, h.2.2.2.1.le hle, h.2.2.2.2.1.le hle, fun p hp => (h.2.2.2.2.2 p hp).le hle⟩

variable (L v) in
/-- A state whose terms are in `u`: plain handles with one proof. -/
structure StateIn (u : TermTable) where
  val : SymState L v
  valid : val.Valid u

variable (L) in
/-- Machines' tables in `u`: the plain handles with one proof. -/
structure TablesIn {d e : Ty} (ms : List (MachineV T d e)) (u : TermTable) where
  val : PerMachine (fun m => Tm (L.sort m.table)) ms
  valid : ∀ p ∈ val.toSigma, p.2.Valid u

@[inline] def StateIn.lift {t t' : TermTable} (S : StateIn L v t) (h : t.Le t') : StateIn L v t' :=
  ⟨S.val, S.valid.le h⟩

@[inline] def TablesIn.lift {d e : Ty} {ms : List (MachineV T d e)} {t t' : TermTable} (xs : TablesIn L ms t)
    (h : t.Le t') : TablesIn L ms t' := ⟨xs.val, fun p hp => (xs.valid p hp).le h⟩

/-- The first machine's table and the others'. -/
@[inline] def TablesIn.uncons {d e : Ty} {m : MachineV T d e} {ms : List (MachineV T d e)} {t : TermTable} :
    TablesIn L (m :: ms) t → TmIn t (L.sort m.table) × TablesIn L ms t
  | ⟨.cons x xs, h⟩ => (⟨x.id, h ⟨m, x⟩ List.mem_cons_self⟩, ⟨xs, fun p hp => h p (List.mem_cons_of_mem _ hp)⟩)

namespace StateIn
variable {t : TermTable} (S : StateIn L v t)

@[inline] def data : TmIn t (L.sort v.data) := ⟨S.val.data.id, S.valid.1⟩
@[inline] def now : TmIn t .int := ⟨S.val.now.id, S.valid.2.1⟩
@[inline] def fresh : TmIn t .int := ⟨S.val.fresh.id, S.valid.2.2.1⟩
@[inline] def nextId : TmIn t .int := ⟨S.val.nextId.id, S.valid.2.2.2.1⟩
@[inline] def pending : TmIn t (L.sort (pendingTable T)) := ⟨S.val.pending.id, S.valid.2.2.2.2.1⟩
@[inline] def tables : TablesIn L v.machines t := ⟨S.val.machines, S.valid.2.2.2.2.2⟩

end StateIn

/-- The state's terms are the solver variables from `b`: the fields in `StateField` order, then the machines'
tables. -/
def SymState.IsVars (X : TermTable) (b : Nat) (S : SymState L v) : Prop :=
  ∀ M, X.den M S.data.id = M.vars (b + StateField.data.index) ∧ X.den M S.now.id = M.vars (b + StateField.now.index) ∧
    X.den M S.fresh.id = M.vars (b + StateField.fresh.index) ∧
    X.den M S.nextId.id = M.vars (b + StateField.nextId.index) ∧
    X.den M S.pending.id = M.vars (b + StateField.pending.index) ∧
    X.dens M (tableTerms S.machines) = (List.range v.machines.length).map fun j => M.vars (b + StateField.all.length + j)

/-- The machines' tables as the solver variables from `k`. -/
def TablesIn.vars {d e : Ty} {t : TermTable} : (ms : List (MachineV T d e)) → (k : Nat) → Grown t (TablesIn L ms)
  | [], _ => .pure ⟨.nil, fun _ h => nomatch h⟩
  | m :: ms, k =>
    (G.var (L.sort m.table) k).bind fun _ x =>
    (TablesIn.vars ms (k + 1)).bind fun h2 xs =>
    .pure ⟨.cons x.tm xs.val, List.forall_mem_cons.2 ⟨x.valid.le h2, xs.valid⟩⟩

theorem TablesIn.vars_keeps {d e : Ty} {t : TermTable} : (ms : List (MachineV T d e)) → (k : Nat) →
    (TablesIn.vars (L := L) (t := t) ms k).Keeps fun X xs => ∀ M,
      X.dens M (tableTerms xs.val) = (List.range ms.length).map fun j => M.vars (k + j)
  | [], _ => fun _ _ _ => rfl
  | _ :: ms, k => by
    unfold TablesIn.vars
    refine Grown.Keeps.bind (G.var_keeps _ k) fun h1 x hx => ?_
    refine Grown.Keeps.bind (TablesIn.vars_keeps ms (k + 1)) fun h2 xs hxs X hX M => ?_
    have e := hxs X hX M
    simp only [dens, tableTerms, List.map_cons, Grown.pure] at e ⊢
    rw [show X.den M x.tm.id = _ from hx X (h2.trans hX) M, e, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map, Nat.add_zero]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp]
    congr 1
    omega

/-- The state as the solver variables from `b`. -/
def StateIn.vars {t : TermTable} (b : Nat) : Grown t (StateIn L v) :=
  (G.var (L.sort v.data) (b + StateField.data.index)).bind fun h1 data =>
  (G.var .int (b + StateField.now.index)).bind fun h2 now =>
  (G.var .int (b + StateField.fresh.index)).bind fun h3 fresh =>
  (G.var .int (b + StateField.nextId.index)).bind fun h4 nextId =>
  (G.var (L.sort (pendingTable T)) (b + StateField.pending.index)).bind fun h5 pending =>
  (TablesIn.vars v.machines (b + StateField.all.length)).bind fun h6 machines =>
  .pure ⟨⟨data.tm, now.tm, fresh.tm, nextId.tm, pending.tm, machines.val⟩, data.valid.le (by le_chain),
    now.valid.le (by le_chain), fresh.valid.le (by le_chain), nextId.valid.le (by le_chain), pending.valid.le h6,
    machines.valid⟩

theorem StateIn.vars_keeps {t : TermTable} (b : Nat) :
    (StateIn.vars (L := L) (v := v) (t := t) b).Keeps fun X S => S.val.IsVars X b := by
  unfold StateIn.vars
  refine Grown.Keeps.bind (G.var_keeps _ _) fun h1 data hdata => ?_
  refine Grown.Keeps.bind (G.var_keeps _ _) fun h2 now hnow => ?_
  refine Grown.Keeps.bind (G.var_keeps _ _) fun h3 fresh hfresh => ?_
  refine Grown.Keeps.bind (G.var_keeps _ _) fun h4 nextId hnextId => ?_
  refine Grown.Keeps.bind (G.var_keeps _ _) fun h5 pending hpending => ?_
  refine Grown.Keeps.bind (TablesIn.vars_keeps _ _) fun h6 machines hmachines X hX M => ?_
  exact ⟨hdata X (by le_chain) M, hnow X (by le_chain) M, hfresh X (by le_chain) M, hnextId X (by le_chain) M,
    hpending X (by le_chain) M, hmachines X hX M⟩

end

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
variable (X : TermTable) (M : SolverModel) (L : Layout) {v : ServiceV T}

def decodePending (lf : LayoutFacts v) (w : Val) : Option (List (Step.Pending T v.event)) :=
  (decodeV (T := lf.table) L (pendingTable T) w).map (pendingList lf)

def PendingSorted (lf : LayoutFacts v) (w : Val) : Prop := Sorted L lf.table (pendingTable T) w

def embedPending {lf : LayoutFacts v} (tbl : PendingVal lf) : Option Val := embedV L (pendingTable T) tbl

def decodeMachines : (ms : List (MachineV T v.data v.event)) → PerMachine (fun m => Tm (L.sort m.table)) ms →
    Option (Step.Machines ms)
  | [], .nil => some .nil
  | m :: _, .cons x xs => (decodeV (T := T) L m.table (X.denOf M x.id)).bind fun tbl =>
    (decodeMachines _ xs).map (.cons (instancesIn m (Ty.down (T := T) _ m.table_isStructureFree tbl)))

def atomsMachinesT {b : TermTable} (W : AtomCheck b) {d e : Ty} : (ms : List (MachineV T d e)) →
    Option ({u : TermTable} → b.Le u → TablesIn L ms u → Grown u (TmIn · .bool))
  | [] => some fun {_} _ _ => G.lit true
  | m :: ms => do
    let f ← atomsT L W T m.table
    let r ← atomsMachinesT W ms
    pure fun {_} h xs =>
      (f h (.of xs.uncons.1)).bind fun h1 c =>
      (r (h.trans h1) (xs.uncons.2.lift h1)).bind fun h2 cs =>
      G.and (c.lift h2) cs

def MachinesSorted : (ms : List (MachineV T v.data v.event)) → PerMachine (fun m => Tm (L.sort m.table)) ms → Prop
  | [], .nil => True
  | m :: ms, .cons x xs => Sorted L T m.table (X.den M x.id) ∧ MachinesSorted ms xs

def embedMachines : {ms : List (MachineV T v.data v.event)} → Step.Machines ms → Option (List Val)
  | _, .nil => some []
  | m :: _, .cons insts sms =>
    (embedV (T := T) L m.table (Ty.up _ m.table_isStructureFree (m.tableOf insts))).bind fun w => (embedMachines sms).map (w :: ·)

def MachinesRel : (ms : List (MachineV T v.data v.event)) → PerMachine (fun m => Tm (L.sort m.table)) ms →
    Step.Machines ms → Prop
  | [], .nil, .nil => True
  | m :: ms, .cons x xs, .cons insts sms =>
    (∃ tbl, RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tbl) (X.den M x.id) ∧ insts = instancesIn m tbl) ∧
      MachinesRel ms xs sms

variable {L} in
/-- Each machine's table: `a`'s where `c` holds, else `b`'s. -/
def TablesIn.ite {d e : Ty} {t : TermTable} (c : TmIn t .bool) : {ms : List (MachineV T d e)} → TablesIn L ms t →
    TablesIn L ms t → Grown t (TablesIn L ms)
  | [], _, _ => .pure ⟨.nil, fun _ h => nomatch h⟩
  | _ :: _, a, b =>
    (G.ite c a.uncons.1 b.uncons.1).bind fun h1 x =>
    (TablesIn.ite (c.lift h1) (a.uncons.2.lift h1) (b.uncons.2.lift h1)).bind fun h2 xs =>
    .pure ⟨.cons x.tm xs.val, List.forall_mem_cons.2 ⟨x.valid.le h2, xs.valid⟩⟩

variable {L} in
theorem TablesIn.ite_keeps {t : TermTable} (c : TmIn t .bool) : {ms : List (MachineV T v.data v.event)} →
    (a b : TablesIn L ms t) → (TablesIn.ite c a b).Keeps fun X r => ∀ M sms,
      MachinesRel X M L ms (if (X.den M c.id).toBool then a.val else b.val) sms → MachinesRel X M L ms r.val sms
  | [], _, _ => fun _ _ _ sms _ => by cases sms; trivial
  | _ :: _, ⟨.cons a as, ha⟩, ⟨.cons b bs, hb⟩ => by
    unfold TablesIn.ite
    refine Grown.Keeps.bind (G.ite_keeps _ _ _) fun h1 x hx => ?_
    refine Grown.Keeps.bind (TablesIn.ite_keeps _ _ _) fun h2 xs hxs X hX M sms h => ?_
    have hx : X.den M x.id = if (X.den M c.id).toBool then X.den M a.id else X.den M b.id := hx X (h2.trans hX) M
    have hxs : ∀ sms, MachinesRel X M L _ (if (X.den M c.id).toBool then as else bs) sms → MachinesRel X M L _ xs.val sms :=
      hxs X hX M
    cases sms with
    | cons insts sms =>
      cases hc : (X.den M c.id).toBool <;> simp only [hc, ite_true, Bool.false_eq_true, ite_false] at hx hxs h <;>
        (obtain ⟨⟨tbl, ht, he⟩, hm⟩ := h; exact ⟨⟨tbl, hx.symm ▸ ht, he⟩, hxs sms hm⟩)

def PendingRel (lf : LayoutFacts v) (w : Val) (ps : List (Step.Pending T v.event)) : Prop :=
  ∃ tbl : PendingVal lf, RelV L (pendingTable T) tbl w ∧ (pendingList lf tbl).Perm ps

structure StateRel (lf : LayoutFacts v) (S : SymState L v) (s : State v) : Prop where
  data : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree s.data) (X.den M S.data.id)
  now : X.den M S.now.id = .int s.now
  fresh : X.den M S.fresh.id = .int (Int.ofNat s.fresh)
  nextId : X.den M S.nextId.id = .int (Int.ofNat s.nextId)
  pending : PendingRel L lf (X.den M S.pending.id) s.pending
  machines : MachinesRel X M L v.machines S.machines s.machines

/-- The state a model's values of the symbolic state make up, with the pending requests of `lf`'s shapes
and the instances in the canonical order; none where a pending wire id is not below the next
one, which a question asserts (`pendingBelowT`). -/
def SymState.decode (lf : LayoutFacts v) (S : SymState L v) : Option (State v) :=
  (decodeV (T := T) L v.data (X.denOf M S.data.id)).bind fun r =>
  (intOf (X.denOf M S.now.id)).bind fun now =>
  (natOf (X.denOf M S.fresh.id)).bind fun fresh =>
  (natOf (X.denOf M S.nextId.id)).bind fun nextId =>
  (decodeV (T := lf.table) L (pendingTable T) (X.denOf M S.pending.id)).bind fun tbl =>
  (decodeMachines X M L v.machines S.machines).bind fun machines =>
  if h : ∀ p ∈ pendingList lf tbl, p.id < nextId then
    some { data := Ty.down (T := T) _ v.data_isStructureFree r, machines, pending := pendingList lf tbl, now, fresh, nextId,
           pending_lt := h, pending_nodup := pendingList_nodup lf tbl }
  else none

def StateIn.wf (lf : LayoutFacts v) {t : TermTable} (S : StateIn L v t) : Option (Grown t (TmIn · .bool)) := do
  let fd ← atomsT L .wf T v.data
  let fp ← atomsT L .wf lf.table (pendingTable T)
  let fm ← atomsMachinesT L .wf v.machines
  pure <|
    (fd (.refl t) (.of S.data)).bind fun h1 c =>
    (fp h1 (.of (S.lift h1).pending)).bind fun h2 cp =>
    (fm (h1.trans h2) (S.lift (h1.trans h2)).tables).bind fun h3 cm =>
    (G.int 0).bind fun h4 z =>
    (G.le z (S.lift (by le_chain)).fresh).bind fun h5 a1 =>
    (G.le (z.lift h5) (S.lift (by le_chain)).nextId).bind fun h6 a2 =>
    (G.and (a1.lift h6) a2).bind fun h7 a3 =>
    (G.and (cp.lift (by le_chain)) (cm.lift (by le_chain))).bind fun h8 a4 =>
    (G.and (a3.lift h8) a4).bind fun h9 a5 =>
    G.and (c.lift (by le_chain)) a5

def StateField.val (s : State v) (r p : Val) : StateField → Val
  | .data => r
  | .now => .int s.now
  | .fresh => .int (Int.ofNat s.fresh)
  | .nextId => .int (Int.ofNat s.nextId)
  | .pending => p

def embedState {lf : LayoutFacts v} (s : State v) (pv : PendingVal lf) : Option (List Val) :=
  (embedV (T := T) L v.data (Ty.up _ v.data_isStructureFree s.data)).bind fun r => (embedPending L pv).bind fun p =>
  (embedMachines L s.machines).map fun ms => StateField.all.map (StateField.val s r p) ++ ms

/-- A step's symbolic input: its kind, and the index of the solver variable each of its values is. -/
inductive SymInput (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (slots : Nat) where
  | command (i : Fin v.commands.length) (caller payload : Nat)
  | query (i : Fin v.queries.length) (caller payload : Nat)
  | response (k : Fin lf.shapes.length) (j : Fin slots) (to value : Nat)
  | event (i : Fin v.subscriptions.length) (value : Nat)
  | clock (advance : Nat)
  | timer (j : Fin v.machines.length) (key : Nat)

inductive StepKind where
  | command (rejection : Ty)
  | query (result : Ty)
  | response
  | event
  | clock

def SymInput.stepKind {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {slots : Nat} : SymInput L v lf slots → StepKind
  | .command i .. => .command (v.commands.get i).rejection
  | .query i .. => .query (v.queries.get i).result
  | .response .. => .response
  | .event .. => .event
  | .clock .. | .timer .. => .clock

def decodeResponse (t : Ty) (to value : Nat) : Option (Input v) :=
  if h : t.isStructureFree T = true then
    (natOf (M.vars to)).bind fun n => (decodeV (T := T) L t (M.vars value)).map fun x => .response n ⟨t, Ty.down _ h x⟩
  else none

def SymInput.decode {lf : LayoutFacts v} {n : Nat} (hc : v.caller.isStructureFree T = true) :
    SymInput L v lf n → Option (Input v)
  | .response k _ to value => decodeResponse M L (responseTy lf.shapes[k].result lf.shapes[k].rejection) to value
  | .command i caller payload =>
    (decodeV (T := T) L v.caller (M.vars caller)).bind fun c =>
    (decodeV (T := T) L _ (M.vars payload)).map fun x => .command i (Ty.down _ hc c) (Ty.down _ (v.commands.get i).payload_isStructureFree x)
  | .query i caller payload =>
    (decodeV (T := T) L v.caller (M.vars caller)).bind fun c =>
    (decodeV (T := T) L _ (M.vars payload)).map fun x => .query i (Ty.down _ hc c) (Ty.down _ (v.queries.get i).payload_isStructureFree x)
  | .event i value => (decodeV (T := T) L _ (M.vars value)).map fun x => .event i (Ty.down _ (v.subscriptions.get i).event_isStructureFree x)
  | .clock advance => (natOf (M.vars advance)).map .clock
  | .timer j k => (decodeV (T := T) L (v.machines.get j).key (M.vars k)).map fun x =>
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
  | .response .. => .response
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

theorem embedMachines_length : {ms : List (MachineV T v.data v.event)} → (sms : Step.Machines ms) → (ws : List Val) →
    embedMachines L sms = some ws → ws.length = ms.length
  | _, .nil, _, h => by simp only [embedMachines, Option.some.injEq] at h; subst h; rfl
  | _ :: _, .cons _ sms, _, h => by
    simp only [embedMachines] at h
    obtain ⟨_, _, h⟩ := bind_some.1 h
    obtain ⟨ws', hws', rfl⟩ := map_some.1 h
    simp [embedMachines_length sms ws' hws']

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

theorem sorted_of_decodePending (lf : LayoutFacts v) {w : Val} {ps : List (Step.Pending T v.event)}
    (h : decodePending L lf w = some ps) : PendingSorted L lf w := by
  obtain ⟨tbl, ht, -⟩ := map_some.1 h; exact decode_sorted _ _ tbl ht

theorem decode_machines {X : TermTable} : (ms : List (MachineV T v.data v.event)) →
    (xs : PerMachine (fun m => Tm (L.sort m.table)) ms) → {sms : Step.Machines ms} →
    decodeMachines X M L ms xs = some sms → MachinesRel X M L ms xs sms
  | [], .nil, _, h => by simp only [decodeMachines, Option.some.injEq] at h; subst h; trivial
  | m :: ms, .cons x xs, _, h => by
    obtain ⟨tbl, ht, h⟩ := bind_some.1 h
    obtain ⟨rest, hrest, rfl⟩ := map_some.1 h
    rw [TermTable.denOf_eq] at ht
    exact ⟨⟨Ty.down _ m.table_isStructureFree tbl, by rw [Ty.up_down]; exact decode_rel _ _ _ ht, rfl⟩,
      decode_machines ms xs hrest⟩

theorem decode_state {X : TermTable} {lf : LayoutFacts v} {S : SymState L v} {s : State v}
    (h : S.decode X M L lf = some s) : StateRel X M L lf S s := by
  obtain ⟨r, hdata, h⟩ := bind_some.1 h
  obtain ⟨now, hnow, h⟩ := bind_some.1 h
  obtain ⟨fr, hfr, h⟩ := bind_some.1 h
  obtain ⟨ni, hni, h⟩ := bind_some.1 h
  obtain ⟨tbl, htbl, h⟩ := bind_some.1 h
  obtain ⟨sms, hsms, h⟩ := bind_some.1 h
  simp only [TermTable.denOf_eq] at hdata hnow hfr hni htbl
  split at h <;> cases h
  refine ⟨?_, intOf_eq hnow, natOf_eq hfr, natOf_eq hni, ⟨tbl, decode_rel _ _ _ htbl, .refl _⟩,
    decode_machines _ _ hsms⟩
  simpa [Ty.up_down] using decode_rel _ _ _ hdata

theorem decode_embedMachines {X : TermTable} : {ms : List (MachineV T v.data v.event)} → (sms : Step.Machines ms) →
    (∀ sm ∈ sms.toSigma, InstancesOk sm.1 sm.2.1) → (xs : PerMachine (fun m => Tm (L.sort m.table)) ms) →
    (ws : List Val) → embedMachines L sms = some ws → X.dens M (tableTerms xs) = ws →
    decodeMachines X M L ms xs = some sms
  | _, .nil, _, .nil, ws, h, _ => by
    simp only [embedMachines, Option.some.injEq] at h; subst h; rfl
  | m :: _, .cons insts sms, hok, .cons x xs, ws, h, hx => by
    simp only [embedMachines] at h
    obtain ⟨w, hw, h⟩ := bind_some.1 h
    obtain ⟨ws', hws', rfl⟩ := map_some.1 h
    simp only [TermTable.dens, tableTerms, List.map_cons, List.cons.injEq] at hx
    have hrest := decode_embedMachines sms (fun sm h => hok sm (by simp [h])) xs ws' hws' hx.2
    simp only [decodeMachines, TermTable.denOf_eq, hx.1, decode_embed _ _ _ hw, Option.bind_some, hrest, Option.map_some]
    rw [Ty.down_up, instancesOf_entries m insts (hok ⟨m, insts⟩ (by simp))]

/-- A state whose values a model gives the solver variables from `b` decodes, from the state's terms, to itself. -/
theorem decode_embedState (b : Nat) {lf : LayoutFacts v} (s : State v)
    (pv : PendingVal lf) (hpv : pendingList lf pv = s.pending)
    (hok : ∀ sm ∈ s.machines.toSigma, InstancesOk sm.1 sm.2.1) (vals : List Val) (h : embedState L s pv = some vals)
    (hM : ∀ j (hj : j < vals.length), M.vars (b + j) = vals[j]) {X : TermTable} {S : SymState L v}
    (hS : S.IsVars X b) : S.decode X M L lf = some s := by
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
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hS M
  have hx : X.dens M (tableTerms S.machines) = ws := by
    rw [e6]
    apply List.ext_getElem (by simp [hlen])
    intro j h1 h2
    have := hM? (StateField.all.length + j)
    rw [StateField.getElem?_rest, List.getElem?_eq_getElem (by simpa using h2)] at this
    simp only [List.getElem_map, List.getElem_range, Nat.add_assoc]
    simpa [eq_comm] using this
  have hdm := decode_embedMachines (X := X) (M := M) s.machines hok S.machines ws hws hx
  simp only [SymState.decode, TermTable.denOf_eq, e1, e2, e3, e4, e5, hf, StateField.val, decode_embed _ _ _ hdata, Option.bind_some,
    intOf, natOf, Int.ofNat_eq_natCast, Int.natCast_nonneg, ite_true, Int.toNat_natCast, decode_embed _ _ _ hp, hdm,
    Ty.down_up]
  have hpv' : pendingList lf pv = s.pending := hpv
  simp only [hpv']
  exact dite_eq_left_of_eq_true (eq_true s.pending_lt)

theorem decode_reachable (b : Nat) (lf : LayoutFacts v) {S : List (AnySite T)} (s : State v)
    (hinv : Step.PendingInv S s) (hkeys : Step.KeysOk s) :
    ∃ pv : PendingVal lf, pendingList lf pv = s.pending ∧ ∀ vals, embedState L s pv = some vals →
      ∀ M : SolverModel, (∀ j (hj : j < vals.length), M.vars (b + j) = vals[j]) →
        ∀ (X : TermTable) (Sy : SymState L v), Sy.IsVars X b → Sy.decode X M L lf = some s := by
  obtain ⟨pv, hpv⟩ := exists_pendingVal lf s.pending (lf.shapes_eq ▸ hinv.shaped) s.pending_nodup
  exact ⟨pv, hpv, fun vals h M hM X Sy hS =>
    decode_embedState b s pv hpv (fun sm h => (hkeys sm h).2.1) vals h hM hS⟩

theorem decode_run [Runnable v] (b : Nat) (lf : LayoutFacts v) {S : List (AnySite T)} (hP : SitesUnique S)
    (hv : v.Reach S) (hord : ∀ m ∈ v.machines, m.key.comparable T = true)
    (hidle : ∀ m ∈ v.machines, m.instances.fn (v.initial, ()) = []) (is : List (Input v)) :
    ∃ pv : PendingVal lf, pendingList lf pv = (run v (Step.State.init v) is).1.pending ∧
      ∀ vals, embedState L (run v (Step.State.init v) is).1 pv = some vals →
      ∀ M : SolverModel, (∀ j (hj : j < vals.length), M.vars (b + j) = vals[j]) →
        ∀ (X : TermTable) (Sy : SymState L v), Sy.IsVars X b →
          Sy.decode X M L lf = some (run v (Step.State.init v) is).1 :=
  decode_reachable b lf _ (run_inv hP hv _ Step.init_inv is) (run_keys _ (Step.init_keys hord hidle) is)

theorem sorted_of_decodeMachines {X : TermTable} : (ms : List (MachineV T v.data v.event)) →
    (xs : PerMachine (fun m => Tm (L.sort m.table)) ms) → {sms : Step.Machines ms} →
    decodeMachines X M L ms xs = some sms → MachinesSorted X M L ms xs
  | [], .nil, _, _ => trivial
  | _ :: ms, .cons _ xs, _, h => by
    obtain ⟨tbl, ht, h⟩ := bind_some.1 h
    obtain ⟨_, hrest, -⟩ := map_some.1 h
    rw [TermTable.denOf_eq] at ht
    exact ⟨decode_sorted _ _ tbl ht, sorted_of_decodeMachines ms xs hrest⟩

theorem decode_query {lf : LayoutFacts v} {n : Nat} {hc : v.caller.isStructureFree T = true}
    {i : Fin v.queries.length} {sc si : Nat} {x : Input v}
    (h : (SymInput.query (L := L) (lf := lf) (slots := n) i sc si).decode M L hc = some x) :
    ∃ caller payload, x = .query i caller payload ∧ RelV (T := T) L v.caller (Ty.up _ hc caller) (M.vars sc) ∧
      RelV (T := T) L (v.queries.get i).payload (Ty.up _ (v.queries.get i).payload_isStructureFree payload)
        (M.vars si) := by
  obtain ⟨c, h1, h⟩ := bind_some.1 h
  obtain ⟨y, h2, rfl⟩ := map_some.1 h
  exact ⟨_, _, rfl, by simpa [Ty.up_down] using decode_rel _ _ _ h1, by simpa [Ty.up_down] using decode_rel _ _ _ h2⟩

theorem decode_command {lf : LayoutFacts v} {n : Nat} {hc : v.caller.isStructureFree T = true}
    {i : Fin v.commands.length} {sc si : Nat} {x : Input v}
    (h : (SymInput.command (L := L) (lf := lf) (slots := n) i sc si).decode M L hc = some x) :
    ∃ caller payload, x = .command i caller payload ∧ RelV (T := T) L v.caller (Ty.up _ hc caller) (M.vars sc) ∧
      RelV (T := T) L (v.commands.get i).payload (Ty.up _ (v.commands.get i).payload_isStructureFree payload)
        (M.vars si) := by
  obtain ⟨c, h1, h⟩ := bind_some.1 h
  obtain ⟨y, h2, rfl⟩ := map_some.1 h
  exact ⟨_, _, rfl, by simpa [Ty.up_down] using decode_rel _ _ _ h1, by simpa [Ty.up_down] using decode_rel _ _ _ h2⟩

theorem decode_event {lf : LayoutFacts v} {n : Nat} {hc : v.caller.isStructureFree T = true}
    {i : Fin v.subscriptions.length} {sv : Nat} {x : Input v}
    (h : (SymInput.event (L := L) (lf := lf) (slots := n) i sv).decode M L hc = some x) :
    ∃ value, x = .event i value ∧ RelV (T := T) L (v.subscriptions.get i).event
      (Ty.up _ (v.subscriptions.get i).event_isStructureFree value) (M.vars sv) := by
  obtain ⟨y, h1, rfl⟩ := map_some.1 h
  exact ⟨_, rfl, by simpa [Ty.up_down] using decode_rel _ _ _ h1⟩

theorem decode_clock {lf : LayoutFacts v} {n : Nat} {hc : v.caller.isStructureFree T = true} {a : Nat}
    {x : Input v} (h : (SymInput.clock (L := L) (lf := lf) (slots := n) a).decode M L hc = some x) :
    ∃ advance : Nat, x = .clock advance ∧ M.vars a = .int (Int.ofNat advance) := by
  obtain ⟨k, h1, rfl⟩ := map_some.1 h
  exact ⟨k, rfl, natOf_eq h1⟩

theorem decode_timer {lf : LayoutFacts v} {n : Nat} {hc : v.caller.isStructureFree T = true}
    {j : Fin v.machines.length} {k : Nat} {x : Input v}
    (h : (SymInput.timer (L := L) (lf := lf) (slots := n) j k).decode M L hc = some x) :
    ∃ t, x = .timer t ∧ t.machine = j ∧ RelV (T := T) L (v.machines.get t.machine).key
      (Ty.up _ (v.machines.get t.machine).key_isStructureFree t.key) (M.vars k) := by
  obtain ⟨y, h2, rfl⟩ := map_some.1 h
  exact ⟨_, rfl, rfl, by simpa [Ty.up_down] using decode_rel _ _ _ h2⟩

theorem decode_response {t : Ty} {to value : Nat} {x : Input v} (h : decodeResponse M L t to value = some x) :
    ∃ (ht : t.isStructureFree T = true) (n : Nat) (y : t.den0 T), x = .response n ⟨t, y⟩ ∧
      M.vars to = .int (Int.ofNat n) ∧ RelV (T := T) L t (Ty.up _ ht y) (M.vars value) := by
  unfold decodeResponse at h
  split at h
  · rename_i ht
    obtain ⟨n, h1, h⟩ := bind_some.1 h
    obtain ⟨y, h2, rfl⟩ := map_some.1 h
    exact ⟨ht, n, _, rfl, natOf_eq h1, by simpa [Ty.up_down] using decode_rel _ _ _ h2⟩
  · cases h

def TimerDen (X : TermTable) (M : SolverModel) (L : Layout) {d e : Ty} (ms : List (MachineV T d e)) :
    Option ((j : Fin ms.length) × Tm (L.sort (ms.get j).key)) → Option (TimerAt ms) → Prop
  | none, none => True
  | some ⟨j, k⟩, some t => j = t.machine ∧
      RelV (T := T) L (ms.get t.machine).key (Ty.up _ (ms.get t.machine).key_isStructureFree t.key) (X.den M k.id)
  | _, _ => False

end


section
variable {L : Layout} {v : ServiceV T}
open TermTable

theorem WfClaim.holds_of_decode {t : Ty} {w : SolverModel → Val} {X : TermTable} {c : Tm .bool}
    (h : WfClaim (L := L) (T := T) t w X c) {M : SolverModel} {y : t.den T} (hd : decodeV L t (w M) = some y) :
    X.Holds M c :=
  ((h M (decode_sorted t _ y hd)).2 (by rw [hd]; rfl))

/-- The machines' tables' checks: exact for whether every table decodes, where each is in its sort. -/
theorem wfMachines_keeps {b : TermTable} : (ms : List (MachineV T v.data v.event)) →
    ∀ f, atomsMachinesT (b := b) L .wf ms = some f → ∀ {u : TermTable} (h : b.Le u) (xs : TablesIn L ms u),
      (f h xs).Keeps fun X c => ∀ M, MachinesSorted X M L ms xs.val →
        (X.Holds M c.tm ↔ (decodeMachines X M L ms xs.val).isSome = true)
  | [], f, hf, _, _, ⟨.nil, _⟩ => by
    simp only [atomsMachinesT, Option.some.injEq] at hf; subst hf
    exact (G.lit_holds true).mono fun X _ hc M _ => iff_of_true ((hc M).2 rfl) rfl
  | m :: ms, g, hg, _, h, ⟨.cons x xs, hv⟩ => by
    simp only [atomsMachinesT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨f, hf, r, hr, rfl⟩ := hg
    refine Grown.Keeps.bind (wfT_keeps (T := T) m.table f hf h (Read.gives_of _)) fun h1 c hc => ?_
    refine Grown.Keeps.bind (wfMachines_keeps ms r hr _ _) fun h2 cs hcs => ?_
    refine (G.and_holds _ _).mono fun X hX ha M hs => ?_
    have l2 := (G.and _ _).le.trans hX
    have e := hc X (h2.trans l2) M
    rw [← TmIn.den_at _ (h1.trans (h2.trans l2)) M] at e
    rw [ha M, TmIn.lift_tm, e hs.1, hcs X l2 M hs.2]
    simp only [decodeMachines, TermTable.denOf_eq, TablesIn.uncons, TablesIn.lift]
    cases decodeV L m.table (X.den M x.id) <;> cases decodeMachines X M L ms xs <;> simp

/-- The state's well-formedness check: where each value is in its sort and the counters are integers, exact for
whether the state decodes. -/
theorem StateIn.wf_keeps {lf : LayoutFacts v} {t : TermTable} {S : StateIn L v t} {b : Grown t (TmIn · .bool)}
    (hb : S.wf L lf = some b) : b.Keeps fun X c => ∀ M, Sorted L T v.data (X.den M S.val.data.id) →
      PendingSorted L lf (X.den M S.val.pending.id) → MachinesSorted X M L v.machines S.val.machines →
      (∃ n, X.den M S.val.now.id = .int n) → (∃ n, X.den M S.val.fresh.id = .int n) →
      (∃ n, X.den M S.val.nextId.id = .int n) →
      (∀ ps, decodePending L lf (X.den M S.val.pending.id) = some ps → ∀ n : Nat, X.den M S.val.nextId.id = .int n →
        ∀ p ∈ ps, p.id < n) →
      (X.Holds M c.tm ↔ (S.val.decode X M L lf).isSome = true) := by
  simp only [StateIn.wf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hb
  obtain ⟨fd, hfd, fp, hfp, fm, hfm, rfl⟩ := hb
  refine Grown.Keeps.bind (wfT_keeps (T := T) v.data fd hfd _ (Read.gives_of _)) fun h1 cr hcr => ?_
  refine Grown.Keeps.bind (wfT_keeps (T := lf.table) (pendingTable T) fp hfp _ (Read.gives_of _)) fun h2 cp hcp => ?_
  refine Grown.Keeps.bind (wfMachines_keeps v.machines fm hfm _ _) fun h3 cm hcm => ?_
  refine Grown.Keeps.bind (G.int_keeps 0) fun h4 z hz => ?_
  refine Grown.Keeps.bind (G.le_keeps _ _) fun h5 a1 ha1 => ?_
  refine Grown.Keeps.bind (G.le_keeps _ _) fun h6 a2 ha2 => ?_
  refine Grown.Keeps.bind (G.and_holds _ _) fun h7 a3 ha3 => ?_
  refine Grown.Keeps.bind (G.and_holds _ _) fun h8 a4 ha4 => ?_
  refine Grown.Keeps.bind (G.and_holds _ _) fun h9 a5 ha5 => ?_
  refine (G.and_holds _ _).mono fun X hX hc M hs hps hms hnow hfr hni hb => ?_
  have l9 := (G.and _ _).le.trans hX
  have ecr := hcr X (by le_chain) M
  have ecp := hcp X (by le_chain) M
  rw [← S.data.den_at (by le_chain : t.Le X) M] at ecr
  rw [← (S.lift h1).pending.den_at (show TermTable.Le _ X by le_chain) M] at ecp
  have hw : X.Holds M cr.tm ↔ (decodeV (T := T) L v.data (X.den M S.val.data.id)).isSome = true := ecr hs
  have hwp : X.Holds M cp.tm ↔ (decodePending L lf (X.den M S.val.pending.id)).isSome = true := by
    rw [ecp hps]; simp only [decodePending, Option.isSome_map]; rfl
  have hwm : X.Holds M cm.tm ↔ (decodeMachines X M L v.machines S.val.machines).isSome = true :=
    hcm X (by le_chain) M hms
  obtain ⟨now, hnow⟩ := hnow
  obtain ⟨fr, hfr⟩ := hfr
  obtain ⟨ni, hni⟩ := hni
  have e1 : X.Holds M a1.tm ↔ 0 ≤ fr := by
    simp only [Holds, TmIn.tm, ha1 X (by le_chain) M, hz X (by le_chain) M, StateIn.fresh, StateIn.lift, hfr]
    exact decide_eq_true_iff
  have e2 : X.Holds M a2.tm ↔ 0 ≤ ni := by
    simp only [Holds, TmIn.tm, ha2 X (by le_chain) M, TmIn.lift_id, hz X (by le_chain) M, StateIn.nextId,
      StateIn.lift, hni]
    exact decide_eq_true_iff
  rw [hc M, TmIn.lift_tm, ha5 X l9 M, TmIn.lift_tm, ha3 X (by le_chain) M, TmIn.lift_tm, ha4 X (by le_chain) M,
    TmIn.lift_tm, TmIn.lift_tm, hw, hwp, hwm, e1, e2]
  have hb' : ∀ ps, decodePending L lf (X.den M S.val.pending.id) = some ps → 0 ≤ ni → ∀ p ∈ ps, (p.id : Int) < ni :=
    fun ps h h0 p hp => by
      have := hb ps h ni.toNat (by rw [hni, Int.toNat_of_nonneg h0]) p hp
      omega
  simp only [SymState.decode, TermTable.denOf_eq, hnow, hfr, hni, intOf, natOf, Option.bind_some]
  rcases hpd : decodeV (T := lf.table) L (pendingTable T) (X.den M S.val.pending.id) with _ | tbl <;>
    cases decodeV L v.data (X.den M S.val.data.id) <;> cases decodeMachines X M L v.machines S.val.machines <;>
    simp [decodePending, hpd]
  all_goals by_cases h1 : 0 ≤ fr <;> by_cases h2 : 0 ≤ ni <;> simp [h1, h2]
  all_goals intro p hp; exact hb' _ (by simp [decodePending, hpd]) h2 p hp

theorem SymState.wf_of_decode {lf : LayoutFacts v} {S : SymState L v} {X : TermTable} {c : Tm .bool}
    (hc : ∀ M, Sorted L T v.data (X.den M S.data.id) →
      PendingSorted L lf (X.den M S.pending.id) → MachinesSorted X M L v.machines S.machines →
      (∃ n, X.den M S.now.id = .int n) → (∃ n, X.den M S.fresh.id = .int n) →
      (∃ n, X.den M S.nextId.id = .int n) →
      (∀ ps, decodePending L lf (X.den M S.pending.id) = some ps → ∀ n : Nat, X.den M S.nextId.id = .int n →
        ∀ p ∈ ps, p.id < n) →
      (X.Holds M c ↔ (S.decode X M L lf).isSome = true))
    {M : SolverModel} {s : State v} (h : S.decode X M L lf = some s) : X.Holds M c := by
  have h' := h
  obtain ⟨r, hdata, h⟩ := bind_some.1 h
  obtain ⟨now, hnow, h⟩ := bind_some.1 h
  obtain ⟨fr, hfr, h⟩ := bind_some.1 h
  obtain ⟨ni, hni, h⟩ := bind_some.1 h
  obtain ⟨tbl, htbl, h⟩ := bind_some.1 h
  obtain ⟨sms, hsms, h⟩ := bind_some.1 h
  simp only [TermTable.denOf_eq] at hdata hnow hfr hni htbl
  split at h
  case isFalse => cases h
  rename_i hlt
  cases h
  have hps : decodePending L lf (X.den M S.pending.id) = some (pendingList lf tbl) := by simp [decodePending, htbl]
  refine (hc M (decode_sorted _ _ r hdata) (sorted_of_decodePending lf hps)
    (sorted_of_decodeMachines _ _ hsms) ⟨now, intOf_eq hnow⟩ ⟨_, natOf_eq hfr⟩ ⟨_, natOf_eq hni⟩ ?_).2
    (by rw [h']; rfl)
  intro ps' hps' n hn p hp
  rw [hps] at hps'; cases hps'
  rw [natOf_eq hni] at hn
  have := hlt p hp
  have h' : (ni : Int) = n := Val.int.inj hn
  omega

end

end Tazuna.Smt
