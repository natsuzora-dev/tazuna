import Tazuna.Smt.Wf
import Tazuna.Semantics.KeysInv
import Tazuna.Semantics.PerMachine

/-! The symbolic state: a service's state between two inputs as terms, so a script can ask about every state at once.
The records are one term of the records' sort, with each table in the slots its layout gives it; the time, the fresh
counter and the next wire id are Ints. The pending requests are one table from wire id to an entry of the service's
pending shapes (`PendingShape`): which requester, which external command or query, which sites its `on_answer` and
`ensures` come from, and the data that varies. A state the terms denote therefore holds only requests of the
program's sites, with distinct wire ids. Each machine's instances are one table from key to state and timer
(`MachineV.table`), decoded in the canonical order of the keys, as the step keeps them. `decode_run` for the state: `decode_state`
reads a model's values as the state they denote, and `decode_embedState` shows that decoding inverts the embedding,
so every state within the bounds whose pending requests are of the shapes (`exists_pendingVal`) and whose instances
are in the step's form (`InstancesOk`) is some model's; every state a run reaches is such a state (`decode_run`). -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- The state's data as terms. -/
structure SymState (L : Layout) (v : ServiceV) (shs : List (PendingShape v.event)) where
  records : Term (L.sort v.records)
  now : Term .int
  fresh : Term .int
  nextId : Term .int
  pending : Term (L.sort (pendingTable shs))
  machines : PerMachine (fun m => Term (L.sort m.table)) v.machines

/-- The constants `v<k>`, `v<k + 1>`, ..., one per machine. -/
def machineVars {L : Layout} {r e : Ty} : (ms : List (MachineV r e)) → Nat → PerMachine (fun m => Term (L.sort m.table)) ms
  | [], _ => .nil
  | _ :: ms, k => .cons (.var k) (machineVars ms (k + 1))

/-- The tables' terms, machines in order. -/
def tableTerms {L : Layout} {r e : Ty} : {ms : List (MachineV r e)} → PerMachine (fun m => Term (L.sort m.table)) ms →
    List (Σ s, Term s)
  | _, .nil => []
  | _, .cons x xs => ⟨_, x⟩ :: tableTerms xs

/-- The state's data before the machines' instance tables, in the order of its constants (`SymState.vars`), its
types (`stateTys`) and its values (`embedState`). -/
inductive StateField where
  | records | now | fresh | nextId | pending

enum_list StateField

/-- Its constant's offset from the state's first. -/
def StateField.index (f : StateField) : Nat := f.ctorIdx

/-- Its type, at the pending shapes `shs`. -/
def StateField.ty (v : ServiceV) (shs : List (PendingShape v.event)) : StateField → Ty
  | .records => v.records
  | .now | .fresh | .nextId => .int
  | .pending => pendingTable shs

theorem StateField.index_lt (f : StateField) : f.index < StateField.all.length := by
  cases f <;> decide

/-- The item at a field's index of a list of the fields' items followed by others. -/
theorem StateField.getElem?_index {α : Type} (g : StateField → α) (rest : List α) (f : StateField) :
    (StateField.all.map g ++ rest)[f.index]? = some (g f) := by
  cases f <;> rfl

/-- The item past the fields' of a list of the fields' items followed by others. -/
theorem StateField.getElem?_rest {α : Type} (g : StateField → α) (rest : List α) (j : Nat) :
    (StateField.all.map g ++ rest)[StateField.all.length + j]? = rest[j]? := by
  rw [List.getElem?_append_right (by simp)]; simp

/-- The symbolic state held by the constants from `v<b>` on: each field's at `v<b + f.index>` and the machines'
instance tables after them. -/
def SymState.vars {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} (b : Nat) : SymState L v shs :=
  ⟨.var (b + StateField.records.index), .var (b + StateField.now.index), .var (b + StateField.fresh.index),
    .var (b + StateField.nextId.index), .var (b + StateField.pending.index),
    machineVars (L := L) v.machines (b + StateField.all.length)⟩

def intOf : Val → Option Int
  | .int n => some n
  | _ => none

def natOf : Val → Option Nat
  | .int n => if 0 ≤ n then some n.toNat else none
  | _ => none

section
variable {e : Ty}


/-- The pending requests' value at the shapes. With no shape the entry type has no value, so the table is empty. -/
abbrev PendingVal (shs : List (PendingShape e)) : Type := (pendingTable shs).den

/-- The pending requests a table codes, in its order. -/
def pendingList (shs : List (PendingShape e)) (tbl : (pendingTable shs).den) : List (Step.Pending e) :=
  tbl.1.map fun (id, x) => pendingOf shs id x

abbrev PendingVal.list {shs : List (PendingShape e)} (tbl : PendingVal shs) : List (Step.Pending e) := pendingList shs tbl

/-- A table's keys are distinct, so the requests it codes have distinct wire ids. -/
theorem pendingList_nodup (shs : List (PendingShape e)) (tbl : PendingVal shs) :
    ((pendingList shs tbl).map (·.id)).Nodup := by
  obtain ⟨l, hu⟩ := tbl
  have e : (pendingList shs ⟨l, hu⟩).map (·.id) = l.map (·.1) := by
    simp only [pendingList, List.map_map]
    exact List.map_congr_left fun x _ => pendingOf_id shs x.1 x.2
  rw [e]
  refine List.pairwise_map.2 (hu.imp fun {a b} h e => ?_)
  have h1 : (@BEq.beq Nat _ a.1 b.1) = false := h.1
  exact Bool.false_ne_true (h1.symm.trans (beq_iff_eq.2 e))

end

section
variable (M : Model) (L : Layout) {v : ServiceV}

/-- The pending requests a model's value codes, at the shapes. -/
def decodePending (shs : List (PendingShape v.event)) (w : Val) : Option (List (Step.Pending v.event)) :=
  (decodeV L (pendingTable shs) w).map (pendingList _)

/-- The pending table's well-formedness: the table's (distinct wire ids, each entry well-formed). -/
def wfPending (shs : List (PendingShape v.event)) (x : Term (L.sort (pendingTable shs))) : Option (Term .bool) := atomsT L .wf (pendingTable shs) x

/-- The pending table's value has its sort's shape, as in every well-sorted model. -/
def PendingSorted (shs : List (PendingShape v.event)) (w : Val) : Prop := Sorted L (pendingTable shs) w

/-- The SMT value of the pending requests' value. -/
def embedPending (shs : List (PendingShape v.event)) (tbl : PendingVal shs) : Option Val := embedV L (pendingTable shs) tbl

/-- The machines' instances the tables' values code, one table per machine. -/
def decodeMachines (T : List TypeDecl) : (ms : List (MachineV v.records v.event)) → PerMachine (fun m => Term (L.sort m.table)) ms →
    Option (Step.Machines ms)
  | [], .nil => some .nil
  | m :: _, .cons x xs => (decodeV L m.table (x.denote M)).bind fun tbl =>
    (decodeMachines T _ xs).map (.cons (instancesIn T m (Ty.down _ m.table_data tbl)))

/-- What `W` asks of every machine's instance table. -/
def atomsMachinesT (W : AtomCheck) {r e : Ty} : (ms : List (MachineV r e)) → PerMachine (fun m => Term (L.sort m.table)) ms →
    Option (Term .bool)
  | [], .nil => some tt
  | m :: ms, .cons x xs => (atomsT L W m.table x).bind fun c => (atomsMachinesT W ms xs).map (.and c ·)

/-- The instance tables' values have their sorts' shape, as in every well-sorted model. -/
def MachinesSorted : (ms : List (MachineV v.records v.event)) → PerMachine (fun m => Term (L.sort m.table)) ms → Prop
  | [], .nil => True
  | m :: ms, .cons x xs => Sorted L m.table (x.denote M) ∧ MachinesSorted ms xs

/-- The SMT values of the machines' instance tables. -/
def embedMachines : {ms : List (MachineV v.records v.event)} → Step.Machines ms → Option (List Val)
  | _, .nil => some []
  | m :: _, .cons insts sms =>
    (embedV L m.table (Ty.up _ m.table_data (m.tableOf insts))).bind fun w => (embedMachines sms).map (w :: ·)

/-- The tables denote the machines' instances: each table's entries, in key order. -/
def MachinesRel (T : List TypeDecl) : (ms : List (MachineV v.records v.event)) → PerMachine (fun m => Term (L.sort m.table)) ms →
    Step.Machines ms → Prop
  | [], .nil, .nil => True
  | m :: ms, .cons x xs, .cons insts sms =>
    (∃ tbl, RelV L m.table (Ty.up _ m.table_data tbl) (x.denote M) ∧ insts = instancesIn T m tbl) ∧
      MachinesRel T ms xs sms

/-- The pending term denotes the pending requests, at the shapes, as a multiset: the table keeps a request in its
slot while the step appends new ones after the others, and no step reads their order (an answer finds its request by
its wire id, which is unique). -/
def PendingRel (shs : List (PendingShape v.event)) (w : Val) (ps : List (Step.Pending v.event)) : Prop :=
  ∃ tbl, RelV L (pendingTable shs) tbl w ∧ (pendingList _ tbl).Perm ps

/-- The terms denote the state: what decoding gives (`decode_state`) and what every step theorem starts from. -/
structure StateRel (T : List TypeDecl) (shs : List (PendingShape v.event)) (S : SymState L v shs) (s : State v) : Prop where
  records : RelV L v.records (Ty.up _ v.records_data s.records) (S.records.denote M)
  now : S.now.denote M = .int s.now
  fresh : S.fresh.denote M = .int (Int.ofNat s.fresh)
  nextId : S.nextId.denote M = .int (Int.ofNat s.nextId)
  pending : PendingRel L shs (S.pending.denote M) s.pending
  machines : MachinesRel M L T v.machines S.machines s.machines

/-- The state whose data a model's values of the symbolic state are, with the pending requests of the shapes `shs`
and the instances in the canonical order of the type table `T`; none where a pending wire id is not below the next
one, which a question asserts (`pendingBelowT`). -/
def SymState.decode {shs : List (PendingShape v.event)} (S : SymState L v shs) (T : List TypeDecl) : Option (State v) :=
  (decodeV L v.records (S.records.denote M)).bind fun r =>
  (intOf (S.now.denote M)).bind fun now =>
  (natOf (S.fresh.denote M)).bind fun fresh =>
  (natOf (S.nextId.denote M)).bind fun nextId =>
  (decodeV L (pendingTable shs) (S.pending.denote M)).bind fun tbl =>
  (decodeMachines M L T v.machines S.machines).bind fun machines =>
  if h : ∀ p ∈ pendingList shs tbl, p.id < nextId then
    some { records := Ty.down _ v.records_data r, machines, pending := pendingList shs tbl, now, fresh, nextId,
           pending_lt := h, pending_nodup := pendingList_nodup shs tbl }
  else none

/-- The well-formedness of the symbolic state, which a script asserts: the records, the pending table and the
instance tables decode and the counters are not negative. -/
def SymState.wf {shs : List (PendingShape v.event)} (S : SymState L v shs) : Option (Term .bool) :=
  (atomsT L .wf v.records S.records).bind fun c => (wfPending L shs S.pending).bind fun cp =>
    (atomsMachinesT L .wf v.machines S.machines).map fun cm =>
    .and c (.and (.and (.le (.int 0) S.fresh) (.le (.int 0) S.nextId)) (.and cp cm))

/-- A field's value in the state `s`, with the records' value `r` and the pending table's `p`. -/
def StateField.val (s : State v) (r p : Val) : StateField → Val
  | .records => r
  | .now => .int s.now
  | .fresh => .int (Int.ofNat s.fresh)
  | .nextId => .int (Int.ofNat s.nextId)
  | .pending => p

/-- The values of the state's data, in the order of `SymState.vars`, with the pending requests as `pv`. -/
def embedState {shs : List (PendingShape v.event)} (s : State v) (pv : PendingVal shs) : Option (List Val) :=
  (embedV L v.records (Ty.up _ v.records_data s.records)).bind fun r => (embedPending L shs pv).bind fun p =>
  (embedMachines L s.machines).map fun ms => StateField.all.map (StateField.val s r p) ++ ms

/-- An input as terms, at the pending shapes `shs` and a pending table of `slots` slots. Which command, query or
subscription an input names is fixed, so each has its own script; the values it carries are terms. An answer's script
fixes the case it asks about: that the `j`-th pending slot holds the request it names as an entry of the `k`-th
pending shape (`answer`), or that no slot holds it as an entry of a shape whose answers have its type `t`
(`unmatched`). -/
inductive SymInput (L : Layout) (v : ServiceV) (shs : List (PendingShape v.event)) (slots : Nat) where
  | command (i : Fin v.commands.length) (caller : Term (L.sort v.caller)) (input : Term (L.sort (v.commands.get i).input))
  | query (i : Fin v.queries.length) (caller : Term (L.sort v.caller)) (input : Term (L.sort (v.queries.get i).input))
  | answer (k : Fin shs.length) (j : Fin slots) (to : Term .int)
      (value : Term (L.sort (answerTy shs[k].output shs[k].rejection)))
  | unmatched (t : Ty) (to : Term .int) (value : Term (L.sort t))
  | event (i : Fin v.subscriptions.length) (value : Term (L.sort (v.subscriptions.get i).event))
  /-- A clock line to `time` that names no timer, or the timer of the machine at `j` whose key is the term. Which
  machine a line names is fixed, so each has its own script. -/
  | clock (time : Term .int) (timer : Option ((j : Fin v.machines.length) × Term (L.sort (v.machines.get j).key)))

/-- The kind of a symbolic input, which fixes the terms its step has (`StepOut`). -/
inductive StepKind where
  | command (rejection : Ty)
  | query (output : Ty)
  | answer
  | unmatched
  | event
  | clock

def SymInput.stepKind {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} {slots : Nat} : SymInput L v shs slots → StepKind
  | .command i .. => .command (v.commands.get i).rejection
  | .query i .. => .query (v.queries.get i).output
  | .answer .. => .answer
  | .unmatched .. => .unmatched
  | .event .. => .event
  | .clock .. => .clock

/-- The answer of the type `t` to the wire id a model's values of the terms denote. -/
def decodeAnswer (t : Ty) (to : Term .int) (value : Term (L.sort t)) : Option (Input v) :=
  if h : t.isData = true then
    (natOf (to.denote M)).bind fun n => (decodeV L t (value.denote M)).map fun x => .answer n ⟨t, Ty.down _ h x⟩
  else none

/-- The input a model's values of the symbolic input denote. -/
def SymInput.decode {shs : List (PendingShape v.event)} {n : Nat} (hc : v.caller.isData = true) :
    SymInput L v shs n → Option (Input v)
  | .answer k _ to value => decodeAnswer M L (answerTy shs[k].output shs[k].rejection) to value
  | .unmatched t to value => decodeAnswer M L t to value
  | .command i caller input =>
    (decodeV L v.caller (caller.denote M)).bind fun c =>
    (decodeV L _ (input.denote M)).map fun x => .command i (Ty.down _ hc c) (Ty.down _ (v.commands.get i).input_data x)
  | .query i caller input =>
    (decodeV L v.caller (caller.denote M)).bind fun c =>
    (decodeV L _ (input.denote M)).map fun x => .query i (Ty.down _ hc c) (Ty.down _ (v.queries.get i).input_data x)
  | .event i value => (decodeV L _ (value.denote M)).map fun x => .event i (Ty.down _ (v.subscriptions.get i).event_data x)
  | .clock time none => (intOf (time.denote M)).map (.clock · none)
  | .clock time (some ⟨j, k⟩) => (intOf (time.denote M)).bind fun t =>
    (decodeV L (v.machines.get j).key (k.denote M)).map fun x =>
      .clock t (some ⟨j, Ty.down _ (v.machines.get j).key_data x⟩)

end

/-- Which functions a step of an input applies, and what an unrolled step's selector tells apart: a command, query or
subscription, an answer (any shape and slot), a clock line that names no timer, and one that names a timer of a
machine. -/
inductive PickKind (v : ServiceV) where
  | command (i : Fin v.commands.length)
  | query (i : Fin v.queries.length)
  | answer
  | event (i : Fin v.subscriptions.length)
  | clock
  | timer (j : Fin v.machines.length)
deriving DecidableEq, Hashable

section
variable {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat}

def SymInput.kind : SymInput L v shs n → PickKind v
  | .command i _ _ => .command i
  | .query i _ _ => .query i
  | .answer .. | .unmatched .. => .answer
  | .event i _ => .event i
  | .clock _ none => .clock
  | .clock _ (some ⟨j, _⟩) => .timer j

def _root_.Tazuna.Ir.Input.kind : Input v → PickKind v
  | .command i _ _ => .command i
  | .query i _ _ => .query i
  | .answer .. => .answer
  | .event i _ => .event i
  | .clock _ none => .clock
  | .clock _ (some t) => .timer t.machine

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
variable {M : Model} {L : Layout} {v : ServiceV}

/-- `decode_run` for the pending requests: the decoded ones are the ones the value denotes. -/
theorem decode_pending (shs : List (PendingShape v.event)) {w : Val} {ps : List (Step.Pending v.event)}
    (h : decodePending L shs w = some ps) : PendingRel L shs w ps := by
  obtain ⟨tbl, ht, rfl⟩ := map_some.1 h
  exact ⟨tbl, decode_rel _ _ _ ht, .refl _⟩

/-- `decode_run` for the instances: the decoded instances are the ones the tables denote. -/
theorem decode_machines (T : List TypeDecl) : (ms : List (MachineV v.records v.event)) → (xs : PerMachine (fun m => Term (L.sort m.table)) ms) →
    {sms : Step.Machines ms} → decodeMachines M L T ms xs = some sms → MachinesRel M L T ms xs sms
  | [], .nil, _, h => by simp only [decodeMachines, Option.some.injEq] at h; subst h; trivial
  | m :: ms, .cons x xs, _, h => by
    obtain ⟨tbl, ht, h⟩ := bind_some.1 h
    obtain ⟨rest, hrest, rfl⟩ := map_some.1 h
    exact ⟨⟨Ty.down _ m.table_data tbl, by rw [Ty.up_down]; exact decode_rel _ _ _ ht, rfl⟩,
      decode_machines T ms xs hrest⟩

/-- `decode_run` for the state: the decoded state is the one the model's values denote. -/
theorem decode_state {shs : List (PendingShape v.event)} {S : SymState L v shs} {T : List TypeDecl} {s : State v}
    (h : S.decode M L T = some s) : StateRel M L T shs S s := by
  obtain ⟨r, hrec, h⟩ := bind_some.1 h
  obtain ⟨now, hnow, h⟩ := bind_some.1 h
  obtain ⟨fr, hfr, h⟩ := bind_some.1 h
  obtain ⟨ni, hni, h⟩ := bind_some.1 h
  obtain ⟨tbl, htbl, h⟩ := bind_some.1 h
  obtain ⟨sms, hsms, h⟩ := bind_some.1 h
  split at h <;> cases h
  refine ⟨?_, intOf_eq hnow, natOf_eq hfr, natOf_eq hni, ⟨tbl, decode_rel _ _ _ htbl, .refl _⟩, decode_machines T _ _ hsms⟩
  simpa [Ty.up_down] using decode_rel _ _ _ hrec

theorem embedMachines_length : {ms : List (MachineV v.records v.event)} → (sms : Step.Machines ms) → (ws : List Val) →
    embedMachines L sms = some ws → ws.length = ms.length
  | _, .nil, _, h => by simp only [embedMachines, Option.some.injEq] at h; subst h; rfl
  | _ :: _, .cons _ sms, _, h => by
    simp only [embedMachines] at h
    obtain ⟨_, _, h⟩ := bind_some.1 h
    obtain ⟨ws', hws', rfl⟩ := map_some.1 h
    simp [embedMachines_length sms ws' hws']

/-- `decode_run` for the instances: decoding inverts the embedding of instances in the step's form. -/
theorem decode_embedMachines (T : List TypeDecl) : {ms : List (MachineV v.records v.event)} → (sms : Step.Machines ms) →
    (∀ sm ∈ sms.toSigma, InstancesOk T sm.1 sm.2.1) → (xs : PerMachine (fun m => Term (L.sort m.table)) ms) → (ws : List Val) →
    embedMachines L sms = some ws → (tableTerms xs).map (·.2.denote M) = ws → decodeMachines M L T ms xs = some sms
  | _, .nil, _, .nil, ws, h, _ => by
    simp only [embedMachines, Option.some.injEq] at h; subst h; rfl
  | m :: _, .cons insts sms, hok, .cons x xs, ws, h, hx => by
    simp only [embedMachines] at h
    obtain ⟨w, hw, h⟩ := bind_some.1 h
    obtain ⟨ws', hws', rfl⟩ := map_some.1 h
    simp only [tableTerms, List.map_cons, List.cons.injEq] at hx
    have hrest := decode_embedMachines T sms (fun sm h => hok sm (by simp [h])) xs ws' hws' hx.2
    simp only [decodeMachines, hx.1, decode_embed _ _ _ hw, Option.bind_some, hrest, Option.map_some]
    rw [Ty.down_up, instancesOf_entries T m insts (hok ⟨m, insts⟩ (by simp))]

theorem machineVars_denotes {L : Layout} {r e : Ty} (M : Model) : (ms : List (MachineV r e)) → (k : Nat) →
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

/-- `decode_run` for the state: decoding inverts the embedding, in any model whose constants hold the embedded values, for a
state whose instances are in the step's form. -/
theorem decode_embedState (b : Nat) (T : List TypeDecl) {shs : List (PendingShape v.event)} (s : State v)
    (pv : PendingVal shs) (hpv : pv.list = s.pending)
    (hok : ∀ sm ∈ s.machines.toSigma, InstancesOk T sm.1 sm.2.1) (vals : List Val) (h : embedState L s pv = some vals)
    (hM : ∀ j (hj : j < vals.length), M.vars (b + j) = vals[j]) :
    (SymState.vars (v := v) (shs := shs) b).decode M L T = some s := by
  obtain ⟨r, hrec, h⟩ := bind_some.1 h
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
  have hdm := decode_embedMachines (M := M) T s.machines hok (machineVars v.machines (b + StateField.all.length)) ws hws hx
  simp only [SymState.decode, SymState.vars, Term.denote, hf, StateField.val, decode_embed _ _ _ hrec, Option.bind_some, intOf, natOf, Int.ofNat_eq_natCast, Int.natCast_nonneg, ite_true, Int.toNat_natCast, decode_embed _ _ _ hp, hdm, Ty.down_up]
  have hpv' : pendingList shs pv = s.pending := hpv
  simp only [hpv']
  exact dite_eq_left_of_eq_true (eq_true s.pending_lt)

/-- Pending requests of the shapes with distinct wire ids are the requests of some value at the shapes, so a state
holding them is some model's when its values fit the slots (`decode_embedState`). -/
theorem exists_pendingVal (shs : List (PendingShape v.event)) : (ps : List (Step.Pending v.event)) →
    (∀ p ∈ ps, AtShapes shs p) → (ps.map (·.id)).Nodup → ∃ pv : PendingVal shs, pv.list = ps := by
  intro ps hps hnd
  induction ps with
  | nil => exact ⟨⟨[], .nil⟩, rfl⟩
  | cons p ps ih =>
    obtain ⟨⟨tbl, hu⟩, htbl⟩ := ih (fun q hq => hps q (by simp [hq])) (List.nodup_cons.1 hnd).2
    obtain ⟨x, hx⟩ := hps p (by simp)
    refine ⟨⟨(p.id, x) :: tbl, List.Pairwise.cons ?_ hu⟩, ?_⟩
    · intro b hb
      have hq : pendingOf shs b.1 b.2 ∈ ps := by
        rw [← htbl]; exact List.mem_map_of_mem (f := fun x => pendingOf shs x.1 x.2) hb
      have hne : (p.id : Nat) ≠ b.1 := fun e =>
        (List.nodup_cons.1 hnd).1 (List.mem_map.2 ⟨_, hq, (pendingOf_id shs b.1 b.2).trans e.symm⟩)
      constructor
      · show (@BEq.beq Nat _ p.id b.1) = false
        exact Bool.eq_false_iff.2 fun h => hne (beq_iff_eq.1 h)
      · show (@BEq.beq Nat _ b.1 p.id) = false
        exact Bool.eq_false_iff.2 fun h => hne (beq_iff_eq.1 h).symm
    · simp only [PendingVal.list, pendingList, List.map_cons] at htbl ⊢
      rw [hx, htbl]

/-- `decode_run` for states that keep the step invariants (`Step.PendingInv`, `Step.KeysOk`): such a state holds pending requests of
the service's shapes and instances in the step's form, so when its values fit the slots the constants of some model
hold it and the symbolic state decodes to it. -/
theorem decode_reachable (b : Nat) (T : List TypeDecl) {P : List AnySite} (s : State v) (hinv : Step.PendingInv P s)
    (hkeys : Step.KeysOk T s) :
    ∃ pv : PendingVal (shapes v), pv.list = s.pending ∧ ∀ vals, embedState L s pv = some vals →
      ∀ M : Model, (∀ j (hj : j < vals.length), M.vars (b + j) = vals[j]) →
        (SymState.vars (v := v) (shs := shapes v) b).decode M L T = some s := by
  obtain ⟨pv, hpv⟩ := exists_pendingVal (shapes v) s.pending hinv.shaped s.pending_nodup
  exact ⟨pv, hpv, fun vals h M hM =>
    decode_embedState b T s pv hpv (fun sm h => (hkeys sm h).2.1) vals h hM⟩

/-- `decode_run` for every state a run reaches from the initial state of a service whose program reaches only `P` and whose
machine keys are ordered (what check requires): no assumption about the state is left. -/
theorem decode_run (b : Nat) (T : List TypeDecl) {P : List AnySite} (hP : SitesUnique P) (hv : v.Reach P)
    (hord : ∀ m ∈ v.machines, m.key.ordered T = true)
    (hidle : ∀ m ∈ v.machines, m.instances.fn (v.initial, ()) = []) (is : List (Input v)) :
    ∃ pv : PendingVal (shapes v), pv.list = (run T v (Step.State.init v) is).1.pending ∧
      ∀ vals, embedState L (run T v (Step.State.init v) is).1 pv = some vals →
      ∀ M : Model, (∀ j (hj : j < vals.length), M.vars (b + j) = vals[j]) →
        (SymState.vars (v := v) (shs := shapes v) b).decode M L T = some (run T v (Step.State.init v) is).1 :=
  decode_reachable b T _ (run_inv T hP hv _ Step.init_inv is) (run_keys T _ (Step.init_keys T hord hidle) is)

/-- The instance tables' well-formedness holds exactly when they decode. -/
theorem wfMachines_iff (T : List TypeDecl) : (ms : List (MachineV v.records v.event)) → (xs : PerMachine (fun m => Term (L.sort m.table)) ms) →
    {c : Term .bool} → atomsMachinesT L .wf ms xs = some c → MachinesSorted M L ms xs →
    (Holds M c ↔ (decodeMachines M L T ms xs).isSome = true)
  | [], .nil, _, hc, _ => by
    simp only [atomsMachinesT, Option.some.injEq] at hc; subst hc
    simp [Holds, tt, Term.denote, Val.toBool, decodeMachines]
  | m :: ms, .cons x xs, _, hc, hs => by
    obtain ⟨c1, hc1, hc⟩ := bind_some.1 hc
    obtain ⟨c2, hc2, rfl⟩ := map_some.1 hc
    rw [holds_and, wf_iff _ _ _ hc1 hs.1, wfMachines_iff T ms xs hc2 hs.2]
    simp only [decodeMachines]
    cases decodeV L m.table (x.denote M) <;> cases decodeMachines M L T ms xs <;> simp

/-- The symbolic state's well-formedness characterizes the states it decodes to: for values of the state's sorts it
holds exactly when they decode, so a model of a script that asserts it is a real state, and no state is lost. -/
theorem wf_decode {shs : List (PendingShape v.event)} {S : SymState L v shs} {T : List TypeDecl} {c : Term .bool}
    (hc : S.wf L = some c)
    (hs : Sorted L v.records (S.records.denote M)) (hp : PendingSorted L shs (S.pending.denote M))
    (hm : MachinesSorted M L v.machines S.machines)
    (hnow : ∃ n, S.now.denote M = .int n)
    (hfr : ∃ n, S.fresh.denote M = .int n) (hni : ∃ n, S.nextId.denote M = .int n)
    (hb : ∀ ps, decodePending L shs (S.pending.denote M) = some ps → ∀ n : Nat, S.nextId.denote M = .int n →
      ∀ p ∈ ps, p.id < n) :
    Holds M c ↔ (S.decode M L T).isSome = true := by
  obtain ⟨cr, hcr, h⟩ := bind_some.1 hc
  obtain ⟨cp, hcp, h⟩ := bind_some.1 h
  obtain ⟨cm, hcm, rfl⟩ := map_some.1 h
  obtain ⟨now, hnow⟩ := hnow
  obtain ⟨fr, hfr⟩ := hfr
  obtain ⟨ni, hni⟩ := hni
  have hw := wf_iff (M := M) v.records S.records cr hcr hs
  have hwp : Holds M cp ↔ (decodePending L shs (S.pending.denote M)).isSome = true := by
    rw [wf_iff _ _ _ hcp hp]; simp only [decodePending, Option.isSome_map]
  have hwm := wfMachines_iff T v.machines S.machines hcm hm
  rw [holds_and, holds_and, holds_and, holds_and, hw, hwp, hwm]
  simp only [Holds, Term.denote, hfr, hni, Val.toInt, Val.toBool, decide_eq_true_eq]
  have hb' : ∀ ps, decodePending L shs (S.pending.denote M) = some ps → 0 ≤ ni → ∀ p ∈ ps, (p.id : Int) < ni :=
    fun ps h h0 p hp => by
      have := hb ps h ni.toNat (by rw [hni, Int.toNat_of_nonneg h0]) p hp
      omega
  simp only [SymState.decode, hnow, hfr, hni, intOf, natOf, Option.bind_some]
  rcases hpd : decodeV L (pendingTable shs) (S.pending.denote M) with _ | tbl <;>
    cases decodeV L v.records (S.records.denote M) <;> cases decodeMachines M L T v.machines S.machines <;>
    simp [decodePending, hpd]
  all_goals by_cases h1 : 0 ≤ fr <;> by_cases h2 : 0 ≤ ni <;> simp [h1, h2]
  all_goals intro p hp; exact hb' _ (by simp [decodePending, hpd]) h2 p hp

theorem sorted_of_decodePending (shs : List (PendingShape v.event)) {w : Val} {ps : List (Step.Pending v.event)}
    (h : decodePending L shs w = some ps) : PendingSorted L shs w := by
  obtain ⟨tbl, ht, -⟩ := map_some.1 h; exact decode_sorted _ _ tbl ht

theorem sorted_of_decodeMachines (T : List TypeDecl) : (ms : List (MachineV v.records v.event)) →
    (xs : PerMachine (fun m => Term (L.sort m.table)) ms) → {sms : Step.Machines ms} →
    decodeMachines M L T ms xs = some sms → MachinesSorted M L ms xs
  | [], .nil, _, _ => trivial
  | _ :: ms, .cons _ xs, _, h => by
    obtain ⟨tbl, ht, h⟩ := bind_some.1 h
    obtain ⟨_, hrest, -⟩ := map_some.1 h
    exact ⟨decode_sorted _ _ tbl ht, sorted_of_decodeMachines T ms xs hrest⟩

/-- Every state a model decodes to satisfies the well-formedness, embedded states among them. -/
theorem wf_of_decodeState {shs : List (PendingShape v.event)} {S : SymState L v shs} {T : List TypeDecl} {c : Term .bool}
    (hc : S.wf L = some c) {s : State v} (h : S.decode M L T = some s) : Holds M c := by
  have h' := h
  obtain ⟨r, hrec, h⟩ := bind_some.1 h
  obtain ⟨now, hnow, h⟩ := bind_some.1 h
  obtain ⟨fr, hfr, h⟩ := bind_some.1 h
  obtain ⟨ni, hni, h⟩ := bind_some.1 h
  obtain ⟨tbl, htbl, h⟩ := bind_some.1 h
  obtain ⟨sms, hsms, h⟩ := bind_some.1 h
  split at h
  case isFalse => cases h
  rename_i hlt
  cases h
  have hps : decodePending L shs (S.pending.denote M) = some (pendingList shs tbl) := by simp [decodePending, htbl]
  refine (wf_decode (T := T) hc (decode_sorted _ _ r hrec) (sorted_of_decodePending shs hps)
    (sorted_of_decodeMachines T _ _ hsms) ⟨now, intOf_eq hnow⟩ ⟨_, natOf_eq hfr⟩ ⟨_, natOf_eq hni⟩ ?_).2
    (by rw [h']; rfl)
  intro ps' hps' n hn p hp
  rw [hps] at hps'; cases hps'
  rw [natOf_eq hni] at hn
  have := hlt p hp
  have h' : (ni : Int) = n := Val.int.inj hn
  omega

/-- `decode_run` for a query's input: the decoded caller and input are the values the model's values code. -/
theorem decode_query {shs : List (PendingShape v.event)} {n : Nat} {hc : v.caller.isData = true}
    {i : Fin v.queries.length} {sc : Term (L.sort v.caller)} {si : Term (L.sort (v.queries.get i).input)} {x : Input v}
    (h : (SymInput.query (shs := shs) (slots := n) i sc si).decode M L hc = some x) :
    ∃ caller input, x = .query i caller input ∧ RelV L v.caller (Ty.up _ hc caller) (sc.denote M) ∧
      RelV L (v.queries.get i).input (Ty.up _ (v.queries.get i).input_data input) (si.denote M) := by
  obtain ⟨c, h1, h⟩ := bind_some.1 h
  obtain ⟨y, h2, rfl⟩ := map_some.1 h
  exact ⟨_, _, rfl, by simpa [Ty.up_down] using decode_rel _ _ _ h1, by simpa [Ty.up_down] using decode_rel _ _ _ h2⟩

/-- `decode_run` for a command's input. -/
theorem decode_command {shs : List (PendingShape v.event)} {n : Nat} {hc : v.caller.isData = true}
    {i : Fin v.commands.length} {sc : Term (L.sort v.caller)} {si : Term (L.sort (v.commands.get i).input)} {x : Input v}
    (h : (SymInput.command (shs := shs) (slots := n) i sc si).decode M L hc = some x) :
    ∃ caller input, x = .command i caller input ∧ RelV L v.caller (Ty.up _ hc caller) (sc.denote M) ∧
      RelV L (v.commands.get i).input (Ty.up _ (v.commands.get i).input_data input) (si.denote M) := by
  obtain ⟨c, h1, h⟩ := bind_some.1 h
  obtain ⟨y, h2, rfl⟩ := map_some.1 h
  exact ⟨_, _, rfl, by simpa [Ty.up_down] using decode_rel _ _ _ h1, by simpa [Ty.up_down] using decode_rel _ _ _ h2⟩

/-- `decode_run` for an event's input. -/
theorem decode_event {shs : List (PendingShape v.event)} {n : Nat} {hc : v.caller.isData = true}
    {i : Fin v.subscriptions.length} {sv : Term (L.sort (v.subscriptions.get i).event)} {x : Input v}
    (h : (SymInput.event (shs := shs) (slots := n) i sv).decode M L hc = some x) :
    ∃ value, x = .event i value ∧ RelV L (v.subscriptions.get i).event (Ty.up _ (v.subscriptions.get i).event_data value) (sv.denote M) := by
  obtain ⟨y, h1, rfl⟩ := map_some.1 h
  exact ⟨_, rfl, by simpa [Ty.up_down] using decode_rel _ _ _ h1⟩

/-- What a clock line's timer term says of the timer it decodes to: the machine it names, and the key's value. -/
def TimerDen (M : Model) (L : Layout) {r e : Ty} (ms : List (MachineV r e)) :
    Option ((j : Fin ms.length) × Term (L.sort (ms.get j).key)) → Option (TimerAt ms) → Prop
  | none, none => True
  | some ⟨j, k⟩, some t => j = t.machine ∧
      RelV L (ms.get t.machine).key (Ty.up _ (ms.get t.machine).key_data t.key) (k.denote M)
  | _, _ => False

/-- `decode_run` for a clock line's input. -/
theorem decode_clock {shs : List (PendingShape v.event)} {n : Nat} {hc : v.caller.isData = true} {st : Term .int}
    {tm : Option ((j : Fin v.machines.length) × Term (L.sort (v.machines.get j).key))} {x : Input v}
    (h : (SymInput.clock (shs := shs) (slots := n) st tm).decode M L hc = some x) :
    ∃ time t, x = .clock time t ∧ st.denote M = .int time ∧ TimerDen M L v.machines tm t := by
  cases tm with
  | none =>
    obtain ⟨t, h1, rfl⟩ := map_some.1 h
    exact ⟨t, none, rfl, intOf_eq h1, trivial⟩
  | some p =>
    obtain ⟨j, k⟩ := p
    obtain ⟨t, h1, h⟩ := bind_some.1 h
    obtain ⟨y, h2, rfl⟩ := map_some.1 h
    exact ⟨t, _, rfl, intOf_eq h1, rfl, by simpa [Ty.up_down] using decode_rel _ _ _ h2⟩

/-- `decode_run` for an answer of the type `t`. -/
theorem decode_answer {t : Ty} {toT : Term .int} {valT : Term (L.sort t)} {x : Input v} (h : decodeAnswer M L t toT valT = some x) :
    ∃ (ht : t.isData = true) (to : Nat) (value : t.den0), x = .answer to ⟨t, value⟩ ∧
      toT.denote M = .int (Int.ofNat to) ∧ RelV L t (Ty.up _ ht value) (valT.denote M) := by
  unfold decodeAnswer at h
  split at h
  · rename_i ht
    obtain ⟨n, h1, h⟩ := bind_some.1 h
    obtain ⟨y, h2, rfl⟩ := map_some.1 h
    exact ⟨ht, n, _, rfl, natOf_eq h1, by simpa [Ty.up_down] using decode_rel _ _ _ h2⟩
  · cases h

end

section
variable (L : Layout) {v : ServiceV}

/-- The input's terms are well formed, as a state's are (`SymState.wf`): each value's slots and ids, and an answer's
wire id not negative. Every script whose models are read as inputs asserts it, so a model's values decode to an
input; every input a model decodes to satisfies it (`SymInput.wf_of_decode`), so no input is lost. -/
def SymInput.wf {shs : List (PendingShape v.event)} {n : Nat} : SymInput L v shs n → Option (Term .bool)
  | .command i caller input => (atomsT L .wf v.caller caller).bind fun c => (atomsT L .wf (v.commands.get i).input input).map (andT c)
  | .query i caller input => (atomsT L .wf v.caller caller).bind fun c => (atomsT L .wf (v.queries.get i).input input).map (andT c)
  | .answer k _ to value => (atomsT L .wf (answerTy shs[k].output shs[k].rejection) value).map (andT (.le (.int 0) to))
  | .unmatched t to value => (atomsT L .wf t value).map (andT (.le (.int 0) to))
  | .event i value => atomsT L .wf (v.subscriptions.get i).event value
  | .clock _ none => some tt
  | .clock _ (some ⟨j, k⟩) => atomsT L .wf (v.machines.get j).key k

end

section
variable {M : Model} {L : Layout} {v : ServiceV}

theorem wfT_of_decodeV {t : Ty} {x : Term (L.sort t)} {c : Term .bool} {y : t.den} (hc : atomsT L .wf t x = some c)
    (h : decodeV L t (x.denote M) = some y) : Holds M c :=
  (wf_iff t x c hc (decode_sorted t _ y h)).2 (by rw [h]; rfl)

theorem natOf_holds {to : Term .int} {k : Nat} (h : natOf (to.denote M) = some k) : Holds M (.le (.int 0) to) := by
  simp [Holds, Term.denote, natOf_eq h, Val.toBool, Val.toInt]

theorem answer_wf_of_decode {t : Ty} {to : Term .int} {value : Term (L.sort t)} {c : Term .bool} {x : Input v} (hc : (atomsT L .wf t value).map (andT (.le (.int 0) to)) = some c)
    (h : decodeAnswer M L t to value = some x) : Holds M c := by
  obtain ⟨cv, hcv, rfl⟩ := map_some.1 hc
  unfold decodeAnswer at h
  split at h
  · obtain ⟨k, h1, h⟩ := bind_some.1 h
    obtain ⟨y, h2, -⟩ := map_some.1 h
    exact (holds_andT _ _).2 ⟨natOf_holds h1, wfT_of_decodeV hcv h2⟩
  · cases h

/-- Every input a model decodes to satisfies the input's well-formedness. -/
theorem SymInput.wf_of_decode {shs : List (PendingShape v.event)} {n : Nat} {hc : v.caller.isData = true}
    {inp : SymInput L v shs n} {c : Term .bool} (hw : inp.wf L = some c) {x : Input v} (h : inp.decode M L hc = some x) :
    Holds M c := by
  cases inp with
  | command i caller input | query i caller input =>
    obtain ⟨c1, hc1, hw⟩ := bind_some.1 hw
    obtain ⟨c2, hc2, rfl⟩ := map_some.1 hw
    obtain ⟨y1, h1, h⟩ := bind_some.1 h
    obtain ⟨y2, h2, -⟩ := map_some.1 h
    exact (holds_andT _ _).2 ⟨wfT_of_decodeV hc1 h1, wfT_of_decodeV hc2 h2⟩
  | answer k j to value => exact answer_wf_of_decode hw h
  | unmatched t to value => exact answer_wf_of_decode hw h
  | event i value =>
    obtain ⟨y, h1, -⟩ := map_some.1 h
    exact wfT_of_decodeV hw h1
  | clock time tm =>
    cases tm with
    | none => cases hw; exact holds_tt
    | some p =>
      obtain ⟨j, k⟩ := p
      obtain ⟨t, -, h⟩ := bind_some.1 h
      obtain ⟨y, h2, -⟩ := map_some.1 h
      exact wfT_of_decodeV hw h2

end

end Tazuna.Smt
