import Tazuna.Semantics.Eval
import Tazuna.Semantics.Order
import Tazuna.Semantics.Rules
import Tazuna.Semantics.PerMachine
import Tazuna.Semantics.Diamond

namespace Tazuna.Ir

namespace Step

def broken (xs : Ty.rules.den0) : List String := xs.filterMap fun (n, b, ()) => if Ty.toBool b then none else some (n : Str).1

structure Instance {r e : Ty} (m : MachineV r e) where
  key : m.key.den0
  state : m.state.den0

def _root_.Tazuna.Ir.instEntries {r e : Ty} (m : MachineV r e) (insts : List (Instance m)) :
    List (m.key.den0 × m.state.den0) :=
  insts.map fun i => (i.key, i.state)

abbrev Instances {r e : Ty} (m : MachineV r e) :=
  { insts : List (Instance m) // KeysUnique (Ty.semWith Dsl.base m.key).2 (instEntries m insts) }

abbrev MachineState (r e : Ty) := (m : MachineV r e) × Instances m

abbrev Machines {r e : Ty} (ms : List (MachineV r e)) := PerMachine (fun m => Instances m) ms

theorem Instances.distinct {r e : Ty} {m : MachineV r e} (l : Instances m) :
    l.1.Pairwise fun a b => (Ty.semWith Dsl.base m.key).2 a.key b.key = false := by
  have := l.2
  unfold KeysUnique instEntries at this
  exact (List.pairwise_map.1 this).imp (·.1)

theorem keysUnique_of_keys {r e : Ty} {m : MachineV r e} {l l' : List (Instance m)} (h : l'.map (·.key) = l.map (·.key))
    (hl : KeysUnique (Ty.semWith Dsl.base m.key).2 (instEntries m l)) :
    KeysUnique (Ty.semWith Dsl.base m.key).2 (instEntries m l') := by
  have e : ∀ l : List (Instance m), KeysUnique (Ty.semWith Dsl.base m.key).2 (instEntries m l) ↔
      (l.map (·.key)).Pairwise fun a b =>
        (Ty.semWith Dsl.base m.key).2 a b = false ∧ (Ty.semWith Dsl.base m.key).2 b a = false := fun l => by
    simp only [KeysUnique, instEntries, List.pairwise_map]
  rw [e] at hl ⊢; rw [h]; exact hl

structure OutLine where
  id : Nat
  external : String
  name : String
  input : WireVal

abbrev Bag (α : Type) := List α

structure Pending (e : Ty) where
  id : Nat
  requester : Requester
  external : String
  request : RequestV e

end Step

open Step

structure State (v : ServiceV) where
  records : v.records.den0
  machines : Machines v.machines
  pending : Bag (Pending v.event)
  now : Int
  fresh : Nat
  nextId : Nat
  pending_lt : ∀ p ∈ pending, p.id < nextId
  pending_nodup : (pending.map (·.id)).Nodup

structure TimerAt {r e : Ty} (ms : List (MachineV r e)) where
  machine : Fin ms.length
  key : (ms.get machine).key.den0

abbrev TimerRef (v : ServiceV) := TimerAt v.machines

inductive Input (v : ServiceV) where
  | command (i : Fin v.commands.length) (caller : v.caller.den0) (input : (v.commands.get i).input.den0)
  | query (i : Fin v.queries.length) (caller : v.caller.den0) (input : (v.queries.get i).input.den0)
  | answer (to : Nat) (value : WireVal)
  | event (i : Fin v.subscriptions.length) (value : (v.subscriptions.get i).event.den0)
  | clock (time : Int) (timer : Option (TimerRef v))

structure InvariantRule where
  machine : Option String
  rule : String
deriving DecidableEq, Hashable, Repr

def InvariantRule.text (b : InvariantRule) : String := match b.machine with
  | some m => m ++ " " ++ b.rule
  | none => b.rule

inductive Inadmissible where
  | callers
  | rules (names : List String)
deriving DecidableEq, Hashable

inductive NotEnabled where
  | unmatched
  | answerBreaks (rules : List String)
  | clockBackwards
  | timerNotDue
  | timerLate
deriving DecidableEq, Hashable

inductive Unaccepted where
  | inadmissible (why : Inadmissible)
  | unlisted
  | undeclared
deriving DecidableEq, Hashable

inductive Fault where
  /-- Service or machine invariants are broken after the step: every broken rule, the service's first, then each
  machine's instances' in key order. -/
  | invariant (broken : List InvariantRule)
  /-- The command's `ensures` rules are broken once its events are applied: every broken rule. -/
  | ensures (command : String) (rules : List String)
  /-- The step took more internal steps than `cascade`. -/
  | cascadeLimit
  /-- An own effect asked for what its target does not accept. check rules out a target no one declares, and an
  unlisted `Own` wherever it can pin down which request a send names; a send it cannot pin down (a handle passed as a
  value, or a function that makes more than one) can still run without `Own` listed, and faults here. -/
  | invalidEffect (name : String) (why : Unaccepted)
deriving DecidableEq, Hashable

inductive Halt where
  | answered (output : WireVal)
  | rejected (rejection : WireVal)
  | invalid (why : Inadmissible)
  | refused (why : NotEnabled)
  | fault (f : Fault)

def Inadmissible.summary : Inadmissible → String
  | .callers => "callers"
  | .rules rs => s!"rules {rs}"

def Halt.summary : Halt → String
  | .answered _ => "answered"
  | .rejected _ => "rejected"
  | .invalid w => s!"invalid {w.summary}"
  | .refused .unmatched => "refused unmatched"
  | .refused (.answerBreaks rs) => s!"refused answerBreaks {rs}"
  | .refused .clockBackwards => "refused clockBackwards"
  | .refused .timerNotDue => "refused timerNotDue"
  | .refused .timerLate => "refused timerLate"
  | .fault (.invariant bs) => s!"fault invariant {bs.map InvariantRule.text}"
  | .fault (.ensures c ns) => s!"fault ensures {c} {ns}"
  | .fault .cascadeLimit => "fault cascadeLimit"
  | .fault (.invalidEffect n (.inadmissible w)) => s!"fault invalidEffect {n} {w.summary}"
  | .fault (.invalidEffect n .unlisted) => s!"fault invalidEffect {n} unlisted"
  | .fault (.invalidEffect n .undeclared) => s!"fault invalidEffect {n} undeclared"

inductive Outcome where
  | accepted
  | halted (h : Halt)

def Outcome.summary : Outcome → String
  | .accepted => "accepted"
  | .halted h => h.summary

structure Result (v : ServiceV) where
  state : State v
  outcome : Outcome
  events : List v.event.den0
  out : Bag OutLine

namespace Step

variable {v : ServiceV}

def State.init (v : ServiceV) : State v :=
  { records := v.initial, machines := PerMachine.ofFn (fun _ => ⟨[], .nil⟩) v.machines, pending := [], now := 0, fresh := 0,
    nextId := 0,
    pending_lt := by simp, pending_nodup := by simp }

def _root_.Tazuna.Ir.State.filterPending (s : State v) (q : Pending v.event → Bool) : State v :=
  { s with pending := s.pending.filter q, pending_lt := fun p hp => s.pending_lt p (List.mem_filter.1 hp).1,
           pending_nodup := (List.filter_sublist.map _).nodup s.pending_nodup }

def timerVal {st : Ty} : (Ty.option (Ty.timer st)).den0 → Option (Int × st.den0)
  | .inl (.inl (d, target, ()), ()) => some ((show Int from d), target)
  | _ => none

def _root_.Tazuna.Ir.MachineV.timerFn {r e : Ty} (m : MachineV r e) :
    (Ty.fn [Ty.timerContext r m.key m.state] (Ty.option (Ty.timer m.state))).den0 :=
  match m.timers with
  | some t => t.due.fn
  | none => fun _ => .inr (.inl ())

def _root_.Tazuna.Ir.MachineV.timerAt {r e : Ty} (m : MachineV r e) (records : r.den0) (key : m.key.den0)
    (st : m.state.den0) : Option (Int × m.state.den0) :=
  timerVal (m.timerFn (.inl (records, key, st, ()), ()))

abbrev timerOf {r e : Ty} {m : MachineV r e} (records : r.den0) (i : Instance m) : Option (Int × m.state.den0) :=
  m.timerAt records i.key i.state

def enter {r e : Ty} (m : MachineV r e) (records : r.den0) (now : Int) (key : m.key.den0) (st : m.state.den0) :
    Instance m × List (Requester × EffectV e) :=
  (⟨key, st⟩, (m.effectAt key st records now).map (.machine m.name ⟨m.key, key⟩, ·))

variable (T : List TypeDecl)

def reactKey {r e : Ty} (m : MachineV r e) (insts : List (Instance m)) (records : r.den0) (now : Int) (ev : e.den0)
    (k : m.key.den0) : Instance m × List (Requester × EffectV e) :=
  match insts.find? ((Ty.semWith Dsl.base m.key).2 k ·.key) with
  | some i => match m.on.fn (.inl (records, k, i.state, now, ()), ev, ()) with
    | .inr (.inl (s, ())) => enter m records now k s
    | _ => (⟨k, i.state⟩, [])
  | none => enter m records now k m.initial

@[simp] theorem reactKey_fst_key {r e : Ty} (m : MachineV r e) (insts : List (Instance m)) (records : r.den0) (now : Int)
    (ev : e.den0) (k : m.key.den0) : (reactKey m insts records now ev k).1.key = k := by
  unfold reactKey
  split
  · split <;> rfl
  · rfl

theorem reacted_unique {r e : Ty} (m : MachineV r e) (insts : List (Instance m)) (records : r.den0) (now : Int)
    (ev : e.den0) {keys : List m.key.den0}
    (h : keys.Pairwise fun a b => (Ty.semWith Dsl.base m.key).2 a b = false ∧ (Ty.semWith Dsl.base m.key).2 b a = false) :
    KeysUnique (Ty.semWith Dsl.base m.key).2 (instEntries m ((keys.map (reactKey m insts records now ev)).map (·.1))) := by
  simpa only [KeysUnique, instEntries, List.map_map, List.pairwise_map, Function.comp_def, reactKey_fst_key] using h

theorem sortBy_dedup_unique (t : Ty) (xs : List t.den0) :
    (Ty.sortBy T t (dedupBy (Ty.semWith Dsl.base t).2 xs)).Pairwise fun a b =>
      (Ty.semWith Dsl.base t).2 a b = false ∧ (Ty.semWith Dsl.base t).2 b a = false :=
  (dedupBy_unique _ xs).perm (List.mergeSort_perm _ _).symm fun h => ⟨h.2, h.1⟩

def machineStep {r e : Ty} (records : r.den0) (now : Int) (ev : e.den0) (m : MachineV r e) (insts : Instances m) :
    Instances m × List (Requester × EffectV e) :=
  let keys := Ty.sortBy T m.key (dedupBy (Ty.semWith Dsl.base m.key).2 (m.instances.fn (records, ())))
  let rs := keys.map (reactKey m insts.1 records now ev)
  (⟨rs.map (·.1), reacted_unique m insts.1 records now ev (sortBy_dedup_unique T m.key _)⟩, rs.flatMap (·.2))

def reactMachines {r e : Ty} (records : r.den0) (now : Int) (ev : e.den0) :
    {ms : List (MachineV r e)} → Machines ms → Machines ms × List (Requester × EffectV e)
  | _, .nil => (.nil, [])
  | _, .cons insts rest =>
    let x := machineStep T records now ev _ insts
    let y := reactMachines records now ev rest
    (.cons x.1 y.1, x.2 ++ y.2)

def react (s : State v) (ev : v.event.den0) : State v × List (Requester × EffectV v.event) :=
  let records := v.apply.fn (.inl (s.records, s.now, ()), ev, ())
  let x := reactMachines T records s.now ev s.machines
  let effs := x.2 ++ v.reactions.flatMap fun x => (x.effectsAt ev records s.now).map (.reaction x.name, ·)
  ({ s with records, machines := x.1 }, effs)

def invariants (s : State v) : List InvariantRule :=
  (broken (v.invariants.fn (s.records, ()))).map (InvariantRule.mk none) ++
    s.machines.toSigma.flatMap fun ⟨m, insts⟩ =>
      (insts.1.flatMap fun i => broken (m.invariants.fn (.inl (s.records, i.key, i.state, s.now, ()), ()))).map
        (InvariantRule.mk (some m.name))

structure Acc (v : ServiceV) where
  state : State v
  events : List v.event.den0 := []
  out : Bag OutLine := []
  out_lt : ∀ o ∈ out, o.id < state.nextId := by simp
  own : List (OwnEffectV v.event) := []

def requestDeclaredBy (name : String) (input output : Ty) (rejection : Option Ty) (xd : String × ExternalDeclaredV) :
    Bool :=
  xd.2.key.same ⟨if rejection.isSome then .externalCommand else .externalQuery, name, [input, output] ++ rejection.toList⟩

def requestOwner (name : String) (input output : Ty) (rejection : Option Ty) (ds : List (String × ExternalDeclaredV)) :
    Option String :=
  (ds.find? (requestDeclaredBy name input output rejection)).map (·.1)

abbrev _root_.Tazuna.Ir.RequestV.declaredBy {e : Ty} (r : RequestV e) : String × ExternalDeclaredV → Bool :=
  requestDeclaredBy r.name r.input r.output r.rejection

abbrev _root_.Tazuna.Ir.RequestV.ownerIn {e : Ty} (r : RequestV e) : List (String × ExternalDeclaredV) → Option String :=
  requestOwner r.name r.input r.output r.rejection

def _root_.Tazuna.Ir.EffectV.isRequest {e : Ty} : EffectV e → Bool
  | .request _ => true
  | .own _ => false

theorem lt_succ_of_append {α : Type} {f : α → Nat} {l : List α} {n : Nat} (h : ∀ x ∈ l, f x < n) {y : α} (hy : f y = n) :
    ∀ x ∈ l ++ [y], f x < n + 1 := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact Nat.lt_succ_of_lt (h x hx)
  · rw [List.mem_singleton.1 hx, hy]; exact Nat.lt_succ_self n

theorem nodup_of_append {α : Type} {f : α → Nat} {l l' : List α} {m : Nat} (h : (l.map f).Nodup) (hlt : ∀ x ∈ l, f x < m)
    (h' : (l'.map f).Nodup) (hge : ∀ x ∈ l', m ≤ f x) : ((l ++ l').map f).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨h, h', ?_⟩
  simp only [List.mem_map]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
  exact absurd (hlt x hx) (by rw [e]; exact Nat.not_lt.2 (hge y hy))

def start (a : Acc v) (effs : List (Requester × EffectV v.event)) : Except Fault (Acc v) :=
  effs.foldlM (fun a (snd, eff) => match eff with
    | .request r => match r.ownerIn v.declared with
      | none => .error (.invalidEffect r.name .undeclared)
      | some x =>
        .ok { a with state := { a.state with pending := a.state.pending ++ [⟨a.state.nextId, snd, x, r⟩],
                                             nextId := a.state.nextId + 1,
                                             pending_lt := lt_succ_of_append a.state.pending_lt rfl,
                                             pending_nodup := nodup_of_append a.state.pending_nodup a.state.pending_lt
                                               (by simp) (by simp) },
                     out := a.out ++ [⟨a.state.nextId, x, r.name, ⟨r.input, r.value⟩⟩],
                     out_lt := lt_succ_of_append a.out_lt rfl }
    | .own o => .ok { a with own := a.own ++ [o] }) a

def applyEvents (a : Acc v) (events : List v.event.den0) : Except Fault (Acc v) :=
  events.foldlM (fun a ev =>
    let r := react T a.state ev
    start { a with state := r.1, events := a.events ++ [ev] } r.2) a

def outside {c : Ty} (x : c.den0) : (Ty.origin c).den0 := .inl (x, ())

def own {c : Ty} : (Ty.origin c).den0 := .inr (.inl ())

def ctx {r i c : Ty} (s : State v) (records : r.den0) (caller : (Ty.origin c).den0) (input : i.den0) :
    (Ty.commandContext r c i).den0 :=
  .inl (records, caller, input, s.now, s.fresh, ())

def queryContext {r i c : Ty} (s : State v) (records : r.den0) (caller : (Ty.origin c).den0) (input : i.den0) :
    (Ty.queryContext r c i).den0 :=
  .inl (records, caller, input, s.now, ())

def admit {i : Ty} (callers : List (Ty.origin v.caller).den0) (accepts : Fun (Ty.fn [i] Ty.rules))
    (caller : (Ty.origin v.caller).den0) (input : i.den0) : Option Inadmissible :=
  if callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 caller) then
    match broken (accepts.fn (input, ())) with
    | [] => none
    | r :: rs => some (.rules (r :: rs))
  else some .callers

def okNil {j : Ty} : (Ty.result Ty.nil j).den0 := .inl (.inl (), ())

inductive Ran (v : ServiceV) (j : Ty) where
  | invalid (why : Inadmissible)
  | rejected (a : Acc v) (rejection : j.den0)
  | accepted (a : Acc v)

def execCommand (a : Acc v) (x : CommandV v.records v.event v.caller) (caller : (Ty.origin v.caller).den0)
    (input : x.input.den0) :
    Except Fault (Ran v x.rejection) :=
  match admit x.callers x.accepts caller input with
  | some w => .ok (.invalid w)
  | none =>
    let cx := ctx a.state a.state.records caller input
    let a := { a with state := { a.state with fresh := a.state.fresh + 1 } }
    match x.decide.fn (cx, ()) with
    | .inl (events, ()) => do
      let a ← applyEvents T a events
      match broken (x.ensures.fn (cx, a.state.records, ())) with
      | n :: ns => .error (.ensures x.name (n :: ns))
      | [] => .ok (.accepted a)
    | .inr (.inl (j, ())) => .ok (.rejected a j)

def execQuery (s : State v) (x : QueryV v.records v.caller) (caller : (Ty.origin v.caller).den0) (input : x.input.den0) :
    Except Inadmissible x.output.den0 :=
  match admit x.callers x.accepts caller input with
  | some w => .error w
  | none => .ok (x.resolve.fn (queryContext s s.records caller input, ()))

def runCommand (a : Acc v) (x : CommandV v.records v.event v.caller) (caller : (Ty.origin v.caller).den0)
    (input : x.input.den0)
    (onAnswer : Fun (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))) : Except Fault (Acc v) := do
  match ← execCommand T a x caller input with
  | .invalid w => .error (.invalidEffect x.name (.inadmissible w))
  | .accepted a => applyEvents T a (onAnswer.fn (okNil, ()))
  | .rejected a j => applyEvents T a (onAnswer.fn (.inr (.inl (j, ())), ()))

def runQuery (a : Acc v) (x : QueryV v.records v.caller) (caller : (Ty.origin v.caller).den0) (input : x.input.den0)
    (onAnswer : Fun (Ty.fn [x.output] (.list v.event))) : Except Fault (Acc v) :=
  match execQuery a.state x caller input with
  | .error w => .error (.invalidEffect x.name (.inadmissible w))
  | .ok o => applyEvents T { a with state := { a.state with fresh := a.state.fresh + 1 } } (onAnswer.fn (o, ()))

def ownCommand (name : String) (i j : Ty) :
    Option ((x : CommandV v.records v.event v.caller) ×' (x ∈ v.commands ∧ i = x.input ∧ j = x.rejection)) :=
  v.commands.attach.findSome? fun ⟨x, hx⟩ => if x.name == name then
    match Ty.same i x.input, Ty.same j x.rejection with
    | some ⟨hi⟩, some ⟨hj⟩ => some ⟨x, hx, hi, hj⟩
    | _, _ => none
  else none

def ownQuery (name : String) (i o : Ty) :
    Option ((x : QueryV v.records v.caller) ×' (x ∈ v.queries ∧ i = x.input ∧ o = x.output)) :=
  v.queries.attach.findSome? fun ⟨x, hx⟩ => if x.name == name then
    match Ty.same i x.input, Ty.same o x.output with
    | some ⟨hi⟩, some ⟨ho⟩ => some ⟨x, hx, hi, ho⟩
    | _, _ => none
  else none

def runOwn (a : Acc v) : OwnEffectV v.event → Except Fault (Acc v)
  | .command name c i j value onAnswer =>
    match Ty.same c v.caller, ownCommand (v := v) name i j with
    | some _, some ⟨x, _, hi, hj⟩ => runCommand T a x own (cast (congrArg Ty.den0 hi) value) (hj ▸ onAnswer)
    | _, _ => .error (.invalidEffect name .unlisted)
  | .query name c i o value onAnswer =>
    match Ty.same c v.caller, ownQuery (v := v) name i o with
    | some _, some ⟨x, _, hi, ho⟩ => runQuery T a x own (cast (congrArg Ty.den0 hi) value) (ho ▸ onAnswer)
    | _, _ => .error (.invalidEffect name .unlisted)

def ownSys (v : ServiceV) : Diamond.StepSystem (Acc v) Fault where
  len a := a.own.length
  pick a i := runOwn T { a with own := a.own.eraseIdx i } a.own[i]
  limit := .cascadeLimit

def settle (fuel : Nat) (a : Acc v) : Except Fault (Acc v) := Diamond.first (ownSys T v) fuel a

theorem settle_agrees {I : Nat → Acc v → Prop} {E : Acc v → Acc v → Prop} (hE : Equivalence E)
    (hS : Diamond.Simulates (ownSys T v) E) (hD : ∀ n, Diamond.Commutes (ownSys T v) (I (n + 1)) E)
    (hI : ∀ n a i b, I (n + 1) a → (ownSys T v).pick a i = .ok b → I n b) (fuel : Nat) (a : Acc v) (ha : I fuel a)
    {r : Except Fault (Acc v)}
    (hr : Diamond.Runs (ownSys T v) fuel a r) : Diamond.Agree E r (settle T fuel a) :=
  Diamond.runs_agree hE hS hD hI fuel a ha hr (Diamond.runs_first _ fuel a)

theorem settle_eq (fuel : Nat) (a : Acc v) : settle T fuel a = match a.own, fuel with
    | [], _ => .ok a
    | _ :: _, 0 => .error .cascadeLimit
    | eff :: rest, f + 1 => runOwn T { a with own := rest } eff >>= settle T f := by
  obtain ⟨st, evs, out, hout, own⟩ := a
  unfold settle
  rw [Diamond.first]
  cases own with
  | nil => rfl
  | cons eff rest =>
    cases fuel with
    | zero => rfl
    | succ f =>
      simp only [ownSys, List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte, Fin.getElem_fin, List.getElem_cons_zero,
        List.eraseIdx_cons_zero, bind, Except.bind]
      cases runOwn T { state := st, events := evs, out := out, out_lt := hout, own := rest } eff <;> rfl

theorem settle_keeps (P : Acc v → Prop)
    (h : ∀ a eff rest, a.own = eff :: rest → P a → ∀ b, runOwn T { a with own := rest } eff = .ok b → P b) :
    (fuel : Nat) → (a : Acc v) → P a → ∀ b, settle T fuel a = .ok b → P b
  | fuel, a, ha, b, hb => by
    rw [settle_eq] at hb
    match hown : a.own, fuel, hb with
    | [], _, hb => cases hb; exact ha
    | _ :: _, 0, hb => cases hb
    | e :: rest, f + 1, hb =>
      simp only [bind, Except.bind] at hb
      split at hb
      · cases hb
      · rename_i a1 h1
        exact settle_keeps P h f a1 (h a e rest hown ha a1 h1) b hb

def ended (s0 : State v) : Except Fault (Acc v) → Result v
  | .error f => ⟨s0, .halted (.fault f), [], []⟩
  | .ok a => match invariants a.state with
    | b :: bs => ⟨s0, .halted (.fault (.invariant (b :: bs))), [], []⟩
    | [] => ⟨a.state, .accepted, a.events, a.out⟩

def finish (s0 : State v) (a : Except Fault (Acc v)) : Result v := ended s0 (a >>= settle T v.cascadeNat)

def fireKey {r e : Ty} (m : MachineV r e) (records : r.den0) (now : Int) (k : m.key.den0) :
    List (Instance m) → Option (List (Instance m) × List (Requester × EffectV e))
  | [] => Option.none
  | i :: is =>
    if (Ty.semWith Dsl.base m.key).2 k i.key then
      match timerOf records i with
      | some (d, target) => if d ≤ now then some ((enter m records now i.key target).1 :: is,
          (enter m records now i.key target).2) else Option.none
      | Option.none => Option.none
    else (fireKey m records now k is).map fun x => (i :: x.1, x.2)

theorem fireKey_keys {r e : Ty} {m : MachineV r e} {records : r.den0} {now : Int} {k : m.key.den0} :
    (l : List (Instance m)) → {x : List (Instance m) × List (Requester × EffectV e)} →
    fireKey m records now k l = some x → x.1.map (·.key) = l.map (·.key)
  | [], _, h => nomatch h
  | i :: is, x, h => by
    unfold fireKey at h
    split at h
    · split at h
      · split at h
        · cases h; rfl
        · cases h
      · cases h
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      simp [fireKey_keys is hy]

def fireIn {r e : Ty} (m : MachineV r e) (records : r.den0) (now : Int) (k : m.key.den0) (insts : Instances m) :
    Option (Instances m × List (Requester × EffectV e)) :=
  (fireKey m records now k insts.1).attach.map fun x =>
    (⟨x.1.1, keysUnique_of_keys (fireKey_keys insts.1 x.2) insts.2⟩, x.1.2)

def fireAt {r e : Ty} (records : r.den0) (now : Int) :
    {ms : List (MachineV r e)} → (j : Fin ms.length) → (ms.get j).key.den0 → Machines ms →
      Option (Machines ms × List (Requester × EffectV e))
  | _ :: _, ⟨0, _⟩, k, .cons insts rest => (fireIn _ records now k insts).map fun x => (.cons x.1 rest, x.2)
  | _ :: _, ⟨j + 1, h⟩, k, .cons insts rest =>
    (fireAt records now ⟨j, Nat.lt_of_succ_lt_succ h⟩ k rest).map fun y => (.cons insts y.1, y.2)

abbrev Stays (now time d : Int) : Prop := time ≤ d ∨ time = now

def timely (s : State v) (time : Int) : Bool :=
  s.machines.toSigma.all fun ⟨m, insts⟩ => match m.bound with
    | some b => insts.1.all fun i => match timerOf s.records i with
      | some (d, _) => decide (Stays s.now time (d + b))
      | none => true
    | none => true

def timelyAt (s : State v) : Input v → Bool
  | .clock time _ => timely s time
  | _ => true

def clockRefusal (s : State v) (time : Int) : Option NotEnabled :=
  if time < s.now then some .clockBackwards else if timely s time then none else some .timerLate

theorem clockRefusal_none {s : State v} {time : Int} :
    clockRefusal s time = none ↔ ¬ time < s.now ∧ timely s time = true := by
  unfold clockRefusal
  by_cases h : time < s.now
  · simp [h]
  · cases timely s time <;> simp [h]

def fire (s : State v) : Option (TimerRef v) → Option (State v × List (Requester × EffectV v.event))
  | none => some (s, [])
  | some t => (fireAt s.records s.now t.machine t.key s.machines).map fun x => ({ s with machines := x.1 }, x.2)

def base (s : State v) : Input v → State v
  | .command .. => { s with fresh := s.fresh + 1 }
  | _ => s

inductive Begun (v : ServiceV) where
  | done (h : Halt)
  | cascade (a : Except Fault (Acc v))

def begin (s : State v) : Input v → Begun v
  | .command i caller input =>
    let c := v.commands.get i
    match execCommand T { state := s } c (outside caller) input with
    | .ok (.invalid w) => .done (.invalid w)
    | .ok (.rejected _ j) => .done (.rejected ⟨c.rejection, j⟩)
    | .error f => .done (.fault f)
    | .ok (.accepted a) => .cascade (.ok a)
  | .query i caller input =>
    let q := v.queries.get i
    match execQuery s q (outside caller) input with
    | .error w => .done (.invalid w)
    | .ok o => .done (.answered ⟨q.output, o⟩)
  | .answer to ⟨t, value⟩ =>
    match s.pending.find? (·.id == to) with
    | none => .done (.refused .unmatched)
    | some p => match Ty.same t (answerTy p.request.output p.request.rejection) with
      | none => .done (.refused .unmatched)
      | some ⟨h⟩ => match broken (p.request.holds (h ▸ value)) with
        | r :: rs => .done (.refused (.answerBreaks (r :: rs)))
        | [] =>
          let s' := s.filterPending (·.id != to)
          .cascade (applyEvents T { state := s' } (p.request.onAnswer.fn (h ▸ value, ())))
  | .event i value => .cascade (applyEvents T { state := s } [(v.subscriptions.get i).wrap.fn (value, ())])
  | .clock time t =>
    match clockRefusal s time with
    | some why => .done (.refused why)
    | none =>
    match fire { s with now := time } t with
    | none => .done (.refused .timerNotDue)
    | some (s', effs) => .cascade (start { state := s' } effs)

def Begun.finish (s0 : State v) : Begun v → Result v
  | .done h => ⟨s0, .halted h, [], []⟩
  | .cascade a => Step.finish T s0 a

@[simp] theorem Begun.finish_done (s0 : State v) (h : Halt) : (Begun.done h).finish T s0 = ⟨s0, .halted h, [], []⟩ :=
  rfl

@[simp] theorem Begun.finish_cascade (s0 : State v) (a : Except Fault (Acc v)) :
    (Begun.cascade a).finish T s0 = Step.finish T s0 a := rfl

def Begun.acc : Begun v → Option (Acc v)
  | .done _ => none
  | .cascade a => a.toOption

end Step

def step (T : List TypeDecl) (v : ServiceV) (s : State v) (x : Input v) : Result v :=
  (Step.begin T s x).finish T (Step.base s x)

namespace Step

variable (T : List TypeDecl) {v : ServiceV}

@[elab_as_elim] theorem step_cases {motive : Result v → Prop} {s : State v} {x : Input v}
    (done : ∀ h, begin T s x = .done h → motive ⟨base s x, .halted h, [], []⟩)
    (cascade : ∀ a, begin T s x = .cascade a → motive (finish T (base s x) a)) : motive (step T v s x) := by
  simp only [step]
  cases hb : begin T s x with
  | done h => exact done h hb
  | cascade a => exact cascade a hb

theorem done_inv {s : State v} {x : Input v} {h : Halt} (hb : begin T s x = .done h) :
    match x with
    | .command i caller input =>
        (∃ w, h = .invalid w ∧
          execCommand T { state := s } (v.commands.get i) (outside caller) input = .ok (.invalid w)) ∨
        (∃ b j, h = .rejected ⟨(v.commands.get i).rejection, j⟩ ∧
          execCommand T { state := s } (v.commands.get i) (outside caller) input = .ok (.rejected b j)) ∨
        ∃ f, h = .fault f ∧ execCommand T { state := s } (v.commands.get i) (outside caller) input = .error f
    | .query i caller input =>
        (∃ w, h = .invalid w ∧ execQuery s (v.queries.get i) (outside caller) input = .error w) ∨
        ∃ o, h = .answered ⟨(v.queries.get i).output, o⟩ ∧
          execQuery s (v.queries.get i) (outside caller) input = .ok o
    | .answer to ⟨t, value⟩ =>
        (h = .refused .unmatched ∧ ∀ p, s.pending.find? (·.id == to) = some p →
          Ty.same t (answerTy p.request.output p.request.rejection) = none) ∨
        ∃ p : Pending v.event, ∃ e : t = answerTy p.request.output p.request.rejection, ∃ rs,
          s.pending.find? (·.id == to) = some p ∧ broken (p.request.holds (e ▸ value)) = rs ∧ rs ≠ [] ∧
          h = .refused (.answerBreaks rs)
    | .event .. => False
    | .clock time t =>
        (∃ why, clockRefusal s time = some why ∧ h = .refused why) ∨
        (clockRefusal s time = none ∧ fire { s with now := time } t = none ∧ h = .refused .timerNotDue) := by
  cases x with
  | command i caller input =>
    simp only [begin] at hb
    split at hb <;> cases hb <;> rename_i he
    · exact .inl ⟨_, rfl, he⟩
    · exact .inr (.inl ⟨_, _, rfl, he⟩)
    · exact .inr (.inr ⟨_, rfl, he⟩)
  | query i caller input =>
    simp only [begin] at hb
    split at hb <;> cases hb <;> rename_i he
    · exact .inl ⟨_, rfl, he⟩
    · exact .inr ⟨_, rfl, he⟩
  | answer to w =>
    obtain ⟨t, value⟩ := w
    simp only [begin] at hb
    split at hb
    · cases hb; rename_i hf; exact .inl ⟨rfl, fun p hp => by rw [hf] at hp; cases hp⟩
    · rename_i p hf
      split at hb
      · cases hb; rename_i hs; exact .inl ⟨rfl, fun p' hp => by rw [hf] at hp; cases hp; exact hs⟩
      · rename_i e _
        split at hb
        · cases hb; rename_i r rs hbr; exact .inr ⟨p, e, _, hf, hbr, nofun, rfl⟩
        · cases hb
  | event => simp only [begin] at hb; cases hb
  | clock time t =>
    simp only [begin] at hb
    split at hb
    · cases hb; rename_i hcr; exact .inl ⟨_, hcr, rfl⟩
    · rename_i hcr
      split at hb
      · cases hb; rename_i hf; exact .inr ⟨hcr, hf, rfl⟩
      · cases hb

def Starts (s : State v) : Input v → Except Fault (Acc v) → Prop
  | .command i caller input, a => ∃ b, a = .ok b ∧
      execCommand T { state := s } (v.commands.get i) (outside caller) input = .ok (.accepted b)
  | .query .., _ => False
  | .answer to ⟨t, value⟩, a => ∃ p : Pending v.event, ∃ e : t = answerTy p.request.output p.request.rejection,
      s.pending.find? (·.id == to) = some p ∧ broken (p.request.holds (e ▸ value)) = [] ∧
      applyEvents T { state := s.filterPending (·.id != to) }
        (p.request.onAnswer.fn (e ▸ value, ())) = a
  | .event i value, a => applyEvents T { state := s } [(v.subscriptions.get i).wrap.fn (value, ())] = a
  | .clock time t, a => ∃ s' effs, clockRefusal s time = none ∧ fire { s with now := time } t = some (s', effs) ∧
      start { state := s' } effs = a

theorem cascade_inv {s : State v} {x : Input v} {a : Except Fault (Acc v)}
    (h : begin T s x = .cascade a) : Starts T s x a := by
  cases x with
  | command i caller input =>
    simp only [begin] at h
    split at h <;> cases h; rename_i he; exact ⟨_, rfl, he⟩
  | query i caller input => simp only [begin] at h; split at h <;> cases h
  | answer to w =>
    obtain ⟨t, value⟩ := w
    simp only [begin] at h
    split at h
    · cases h
    · rename_i p hf
      split at h
      · cases h
      · rename_i e _
        split at h
        · cases h
        · cases h; rename_i hb; exact ⟨p, e, hf, hb, rfl⟩
  | event => simp only [begin] at h; cases h; rfl
  | clock time t =>
    simp only [begin] at h
    split at h
    · cases h
    · rename_i hcr
      split at h
      · cases h
      · cases h; rename_i s' effs hf; exact ⟨s', effs, hcr, hf, rfl⟩

abbrev begins (s : State v) (x : Input v) : Option (Acc v) := (begin T s x).acc

theorem begins_inv {s : State v} {x : Input v} {a : Acc v} (h : begins T s x = some a) : Starts T s x (.ok a) := by
  simp only [begins] at h
  cases hb : begin T s x with
  | done _ => simp [hb, Begun.acc] at h
  | cascade e =>
    obtain rfl : e = .ok a := by cases e <;> simp_all [Begun.acc, Except.toOption]
    exact cascade_inv T hb

theorem begins_of_cascade {s : State v} {x : Input v} {a : Acc v}
    (h : begin T s x = .cascade (.ok a)) : begins T s x = some a := by
  simp [begins, h, Begun.acc, Except.toOption]

theorem step_done {s : State v} {x : Input v} {h : Halt} (hb : begin T s x = .done h) :
    step T v s x = ⟨base s x, .halted h, [], []⟩ := by
  simp only [step, hb, Begun.finish_done]

theorem query_done (s : State v) (i : Fin v.queries.length) (caller : v.caller.den0)
    (input : (v.queries.get i).input.den0) : ∃ h, begin T s (.query i caller input) = .done h ∧
      step T v s (.query i caller input) = ⟨s, .halted h, [], []⟩ := by
  have : ∃ h, begin T s (.query i caller input) = .done h := by simp only [begin]; split <;> exact ⟨_, rfl⟩
  obtain ⟨h, hb⟩ := this
  exact ⟨h, hb, step_done T hb⟩

theorem step_unmatched {s : State v} {to : Nat} {t : Ty} {value : t.den0}
    (h : ∀ p, s.pending.find? (·.id == to) = some p → Ty.same t (answerTy p.request.output p.request.rejection) = none) :
    step T v s (.answer to ⟨t, value⟩) = ⟨s, .halted (.refused .unmatched), [], []⟩ := by
  cases hf : s.pending.find? (·.id == to) with
  | none => simp only [step, begin, hf, Begun.finish_done, base]
  | some p => simp only [step, begin, hf, h p hf, Begun.finish_done, base]

theorem step_clockRefused {s : State v} {time : Int} {t : Option (TimerRef v)} {why : NotEnabled}
    (h : clockRefusal s time = some why) : step T v s (.clock time t) = ⟨s, .halted (.refused why), [], []⟩ := by
  simp only [step, begin, h, Begun.finish_done, base]

theorem step_timerNotDue {s : State v} {time : Int} {t : Option (TimerRef v)} (h : clockRefusal s time = none)
    (hf : fire { s with now := time } t = none) :
    step T v s (.clock time t) = ⟨s, .halted (.refused .timerNotDue), [], []⟩ := by
  simp only [step, begin, h, hf, Begun.finish_done, base]

theorem finish_outcome (s0 : State v) (a : Except Fault (Acc v)) :
    (finish T s0 a).outcome = .accepted ∨ ∃ f, (finish T s0 a).outcome = .halted (.fault f) := by
  unfold finish ended
  split
  · exact .inr ⟨_, rfl⟩
  · split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl

theorem finish_quiet (s0 : State v) (a : Except Fault (Acc v)) (h : (finish T s0 a).outcome ≠ .accepted) :
    (finish T s0 a).events = [] ∧ (finish T s0 a).out = [] := by
  unfold finish ended at h ⊢
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · rename_i hs _ hi; simp [hs, hi] at h

theorem step_quiet {s : State v} {x : Input v} (h : (step T v s x).outcome ≠ .accepted) :
    (step T v s x).events = [] ∧ (step T v s x).out = [] := by
  revert h
  exact step_cases T (fun _ _ _ => ⟨rfl, rfl⟩) (fun a _ h => finish_quiet T _ a h)

theorem step_keeps (P : State v → Prop) {s : State v} {x : Input v} (hs : P s) (hf : P { s with fresh := s.fresh + 1 })
    (hfin : ∀ s0 a, P s0 → begin T s x = .cascade a → P (finish T s0 a).state) :
    P (step T v s x).state := by
  have hb : P (base s x) := by cases x <;> assumption
  exact step_cases (motive := fun r => P r.state) T (fun _ _ => hb) (fun a h => hfin _ a hb h)

theorem runOwn_cases {a b : Acc v} {eff : OwnEffectV v.event} (h : runOwn T a eff = .ok b) :
    (∃ x ∈ v.commands, ∃ name value onAnswer, eff = .command name v.caller x.input x.rejection value onAnswer ∧
      runCommand T a x own value onAnswer = .ok b) ∨
    ∃ x ∈ v.queries, ∃ name value onAnswer, eff = .query name v.caller x.input x.output value onAnswer ∧
      runQuery T a x own value onAnswer = .ok b := by
  cases eff with
  | command name c i j value onAnswer =>
    revert h
    unfold runOwn
    dsimp only
    generalize Ty.same c v.caller = oc
    generalize ownCommand (v := v) name i j = ox
    cases oc with
    | none => intro h; cases h
    | some hc =>
      cases ox with
      | none => intro h; cases h
      | some x =>
        obtain ⟨hc⟩ := hc
        obtain ⟨x, hmem, hi, hj⟩ := x
        subst hc hi hj
        exact fun h => .inl ⟨x, hmem, name, value, onAnswer, rfl, h⟩
  | query name c i o value onAnswer =>
    revert h
    unfold runOwn
    dsimp only
    generalize Ty.same c v.caller = oc
    generalize ownQuery (v := v) name i o = ox
    cases oc with
    | none => intro h; cases h
    | some hc =>
      cases ox with
      | none => intro h; cases h
      | some x =>
        obtain ⟨hc⟩ := hc
        obtain ⟨x, hmem, hi, ho⟩ := x
        subst hc hi ho
        exact fun h => .inr ⟨x, hmem, name, value, onAnswer, rfl, h⟩

end Step

def run (T : List TypeDecl) (v : ServiceV) : State v → List (Input v) → State v × List (Result v)
  | s, [] => (s, [])
  | s, i :: is =>
    let r := step T v s i
    let (s', rest) := run T v r.state is
    (s', r :: rest)

end Tazuna.Ir
