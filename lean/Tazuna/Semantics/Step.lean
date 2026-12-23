import Tazuna.Semantics.Eval
import Tazuna.Semantics.Order
import Tazuna.Semantics.Rules
import Tazuna.Semantics.PerMachine

namespace Tazuna.Ir

variable {T : Signatures}

namespace Step

theorem broken_rulesAt_eq {T : Program} {t : Ty} (rs : List (RuleV T t)) (x : t.den0 T) :
    broken (rulesAt rs x) = (rs.filter fun r => !Ty.toBool (r.holds.fn (x, ()))).map (·.name.1) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    unfold broken rulesAt at ih ⊢
    show List.filterMap _ ((r.name, r.holds.fn (x, ()), ()) :: List.map _ rs) = _
    cases h : Ty.toBool (r.holds.fn (x, ())) <;> simp only [List.filterMap, h, List.filter_cons] <;> simp <;> exact ih

theorem broken_rulesAt {T : Program} {t : Ty} (rs : List (RuleV T t)) (x : t.den0 T) : ∀ n ∈ broken (rulesAt rs x), n ∈ RuleV.names rs := by
  intro n hn
  rw [broken_rulesAt_eq] at hn
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hn
  exact List.mem_map_of_mem (f := fun y : RuleV T t => y.name.1) (List.mem_filter.1 hr).1

structure Instance {d e : Ty} (m : MachineV T d e) where
  key : m.key.den0 T
  state : m.state.den0 T

def _root_.Tazuna.Ir.instEntries {d e : Ty} (m : MachineV T d e) (insts : List (Instance m)) :
    List (m.key.den0 T × m.state.den0 T) :=
  insts.map fun i => (i.key, i.state)

abbrev Instances {d e : Ty} (m : MachineV T d e) :=
  { insts : List (Instance m) // KeysUnique (Ty.semWith Dsl.base T m.key).2 (instEntries m insts) }

abbrev MachineState (T : Signatures) (d e : Ty) := (m : MachineV T d e) × Instances m

abbrev Machines {d e : Ty} (ms : List (MachineV T d e)) := PerMachine (fun m => Instances m) ms

theorem Instances.distinct {d e : Ty} {m : MachineV T d e} (l : Instances m) :
    l.1.Pairwise fun a b => (Ty.semWith Dsl.base T m.key).2 a.key b.key = false := by
  have := l.2
  unfold KeysUnique instEntries at this
  exact (List.pairwise_map.1 this).imp (·.1)

theorem keysUnique_of_keys {d e : Ty} {m : MachineV T d e} {l l' : List (Instance m)} (h : l'.map (·.key) = l.map (·.key))
    (hl : KeysUnique (Ty.semWith Dsl.base T m.key).2 (instEntries m l)) :
    KeysUnique (Ty.semWith Dsl.base T m.key).2 (instEntries m l') := by
  have e : ∀ l : List (Instance m), KeysUnique (Ty.semWith Dsl.base T m.key).2 (instEntries m l) ↔
      (l.map (·.key)).Pairwise fun a b =>
        (Ty.semWith Dsl.base T m.key).2 a b = false ∧ (Ty.semWith Dsl.base T m.key).2 b a = false := fun l => by
    simp only [KeysUnique, instEntries, List.pairwise_map]
  rw [e] at hl ⊢; rw [h]; exact hl

structure OutLine (T : Signatures) where
  id : Nat
  external : String
  name : String
  payload : WireVal T

abbrev Bag (α : Type) := List α

structure Pending (T : Signatures) (e : Ty) where
  id : Nat
  requester : Requester T
  external : String
  request : ExternalRequestV T e

end Step

open Step

structure State (v : ServiceV T) where
  data : v.data.den0 T
  machines : Machines v.machines
  pending : Bag (Pending T v.event)
  now : Int
  fresh : Nat
  nextId : Nat
  pending_lt : ∀ p ∈ pending, p.id < nextId
  pending_nodup : (pending.map (·.id)).Nodup

structure TimerAt {d e : Ty} (ms : List (MachineV T d e)) where
  machine : Fin ms.length
  key : (ms.get machine).key.den0 T

abbrev TimerRef (v : ServiceV T) := TimerAt v.machines

inductive Input (v : ServiceV T) where
  | command (i : Fin v.commands.length) (caller : v.caller.den0 T) (payload : (v.commands.get i).payload.den0 T)
  | query (i : Fin v.queries.length) (caller : v.caller.den0 T) (payload : (v.queries.get i).payload.den0 T)
  | response (to : Nat) (value : WireVal T)
  | event (i : Fin v.subscriptions.length) (value : (v.subscriptions.get i).event.den0 T)
  /-- Time moves on by `advance` milliseconds, and no timer fires. -/
  | clock (advance : Nat)
  /-- The instance's timer fires, at the time the state is at. -/
  | timer (timer : TimerRef v)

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
  | responseBreaks
  | timerNotDue
  | timerLate
deriving DecidableEq, Hashable

inductive Fault where
  /-- Service or machine invariants are broken after the step: every broken rule, the service's first, then each
  machine's instances' in key order. -/
  | invariant (broken : List InvariantRule)
  /-- The command's `ensures` rules are broken once its events are applied: every broken rule. -/
  | ensures (command : String) (rules : List String)
  /-- The step took more internal steps than the service's `cascade_limit`. -/
  | cascadeLimit
  /-- An own request's payload breaks rules of its command's or query's `validates`: every broken rule. Check passes
  only own requests to an own command or query, which no callers list refuses. -/
  | invalidOwnRequest (name : String) (rules : List String)
deriving DecidableEq, Hashable

inductive Halt (T : Signatures) where
  | resolved (result : WireVal T)
  | rejected (rejection : WireVal T)
  | invalid (why : Inadmissible)
  | notEnabled (why : NotEnabled)
  | fault (f : Fault)

def Inadmissible.summary : Inadmissible → String
  | .callers => "callers"
  | .rules rs => s!"rules {rs}"

def Halt.summary : Halt T → String
  | .resolved _ => "resolved"
  | .rejected _ => "rejected"
  | .invalid w => s!"invalid {w.summary}"
  | .notEnabled .unmatched => "notEnabled unmatched"
  | .notEnabled .responseBreaks => "notEnabled responseBreaks"
  | .notEnabled .timerNotDue => "notEnabled timerNotDue"
  | .notEnabled .timerLate => "notEnabled timerLate"
  | .fault (.invariant bs) => s!"fault invariant {bs.map InvariantRule.text}"
  | .fault (.ensures c ns) => s!"fault ensures {c} {ns}"
  | .fault .cascadeLimit => "fault cascadeLimit"
  | .fault (.invalidOwnRequest n rs) => s!"fault invalidOwnRequest {n} rules {rs}"

inductive Outcome (T : Signatures) where
  | accepted
  | halted (h : Halt T)

def Outcome.summary : Outcome T → String
  | .accepted => "accepted"
  | .halted h => h.summary

/-- Whether a step with this outcome reaches a state before its invariant check: accepted, or broken by an invariant
there (`step_settled`, `settled_of_settles`). -/
def Outcome.settles : Outcome T → Bool
  | .accepted | .halted (.fault (.invariant _)) => true
  | _ => false

structure Stepped (v : ServiceV T) where
  state : State v
  outcome : Outcome T
  events : List (v.event.den0 T)
  out : Bag (OutLine T)

namespace Step

variable {T : Program} {v : ServiceV T}

def State.init (v : ServiceV T) : State v :=
  { data := v.initial, machines := PerMachine.ofFn (fun _ => ⟨[], .nil⟩) v.machines, pending := [], now := 0, fresh := 0,
    nextId := 0,
    pending_lt := by simp, pending_nodup := by simp }

def _root_.Tazuna.Ir.State.filterPending (s : State v) (q : Pending T v.event → Bool) : State v :=
  { s with pending := s.pending.filter q, pending_lt := fun p hp => s.pending_lt p (List.mem_filter.1 hp).1,
           pending_nodup := (List.filter_sublist.map _).nodup s.pending_nodup }

def timerVal {st : Ty} : (Ty.option (Ty.timer st)).den0 T → Option (Int × st.den0 T)
  | .inl (.inl (d, target, ()), ()) => some ((show Int from d), target)
  | _ => none

def _root_.Tazuna.Ir.MachineV.timerFn {d e : Ty} (m : MachineV T d e) :
    (Ty.fn [Ty.timerContext d m.key m.state] (Ty.option (Ty.timer m.state))).den0 T :=
  match m.timers with
  | some t => t.due.fn
  | none => fun _ => .inr (.inl ())

def _root_.Tazuna.Ir.MachineV.timerAt {d e : Ty} (m : MachineV T d e) (data : d.den0 T) (key : m.key.den0 T)
    (st : m.state.den0 T) : Option (Int × m.state.den0 T) :=
  timerVal (m.timerFn (.inl (data, key, st, ()), ()))

abbrev timerOf {d e : Ty} {m : MachineV T d e} (data : d.den0 T) (i : Instance m) : Option (Int × m.state.den0 T) :=
  m.timerAt data i.key i.state

def enter {d e : Ty} (m : MachineV T d e) (data : d.den0 T) (now : Int) (key : m.key.den0 T) (st : m.state.den0 T) :
    Instance m × List (Requester T × RequestV T e) :=
  (⟨key, st⟩, (m.entryAt key st data now).map (.machine m.name ⟨m.key, key⟩, ·))

def reactKey {d e : Ty} (m : MachineV T d e) (insts : List (Instance m)) (data : d.den0 T) (now : Int) (ev : e.den0 T)
    (k : m.key.den0 T) : Instance m × List (Requester T × RequestV T e) :=
  match insts.find? (Ty.eqWith Dsl.base T m.key k ·.key) with
  | some i => match m.on.fn (.inl (data, k, i.state, now, ()), ev, ()) with
    | .inr (.inl (s, ())) => enter m data now k s
    | _ => (⟨k, i.state⟩, [])
  | none => enter m data now k m.initial

@[simp] theorem reactKey_fst_key {d e : Ty} (m : MachineV T d e) (insts : List (Instance m)) (data : d.den0 T) (now : Int)
    (ev : e.den0 T) (k : m.key.den0 T) : (reactKey m insts data now ev k).1.key = k := by
  unfold reactKey
  split
  · split <;> rfl
  · rfl

theorem reacted_unique {d e : Ty} (m : MachineV T d e) (insts : List (Instance m)) (data : d.den0 T) (now : Int)
    (ev : e.den0 T) {keys : List (m.key.den0 T)}
    (h : keys.Pairwise fun a b => (Ty.semWith Dsl.base T m.key).2 a b = false ∧ (Ty.semWith Dsl.base T m.key).2 b a = false) :
    KeysUnique (Ty.semWith Dsl.base T m.key).2 (instEntries m ((keys.map (reactKey m insts data now ev)).map (·.1))) := by
  simpa only [KeysUnique, instEntries, List.map_map, List.pairwise_map, Function.comp_def, reactKey_fst_key] using h

theorem sortBy_dedup_unique (t : Ty) (xs : List (t.den0 T)) :
    (Ty.sortBy t (dedupBy (Ty.eqWith Dsl.base T t) xs)).Pairwise fun a b =>
      (Ty.semWith Dsl.base T t).2 a b = false ∧ (Ty.semWith Dsl.base T t).2 b a = false := by
  rw [Ty.eqWith_eq]
  exact (dedupBy_unique _ xs).perm (List.mergeSort_perm _ _).symm fun h => ⟨h.2, h.1⟩

def machineStep {d e : Ty} (data : d.den0 T) (now : Int) (ev : e.den0 T) (m : MachineV T d e) (insts : Instances m) :
    Instances m × List (Requester T × RequestV T e) :=
  let keys := Ty.sortBy m.key (dedupBy (Ty.eqWith Dsl.base T m.key) (m.instances.fn (data, ())))
  let rs := keys.map (reactKey m insts.1 data now ev)
  (⟨rs.map (·.1), reacted_unique m insts.1 data now ev (sortBy_dedup_unique m.key _)⟩, rs.flatMap (·.2))

def reactMachines {d e : Ty} (data : d.den0 T) (now : Int) (ev : e.den0 T) :
    {ms : List (MachineV T d e)} → Machines ms → Machines ms × List (Requester T × RequestV T e)
  | _, .nil => (.nil, [])
  | _, .cons insts rest =>
    let x := machineStep data now ev _ insts
    let y := reactMachines data now ev rest
    (.cons x.1 y.1, x.2 ++ y.2)

def react (s : State v) (ev : v.event.den0 T) : State v × List (Requester T × RequestV T v.event) :=
  let data := v.apply.fn (.inl (s.data, s.now, ()), ev, ())
  let x := reactMachines data s.now ev s.machines
  let reqs := x.2 ++ v.reactions.flatMap fun x => (x.requestsAt ev data s.now).map (.reaction x.name, ·)
  ({ s with data, machines := x.1 }, reqs)

def invariants (s : State v) : List InvariantRule :=
  (broken (rulesAt v.invariants s.data)).map (InvariantRule.mk none) ++
    s.machines.toSigma.flatMap fun ⟨m, insts⟩ =>
      (insts.1.flatMap fun i => broken (rulesAt m.invariants (.inl (s.data, i.key, i.state, s.now, ())))).map
        (InvariantRule.mk (some m.name))

theorem invariants_init (h : broken (rulesAt v.invariants v.initial) = []) : invariants (State.init v) = [] := by
  simp [invariants, State.init, h]

def requestDeclaredBy {T : Signatures} (name : HandleName) (payload result : Ty) (rejection : Option Ty) (xd : String × (ExternalDeclaredV T)) :
    Bool :=
  xd.2.key.same ⟨if rejection.isSome then .externalCommand else .externalQuery, name, [payload, result] ++ rejection.toList⟩

def requestOwner {T : Signatures} (name : HandleName) (payload result : Ty) (rejection : Option Ty) (ds : List (String × (ExternalDeclaredV T))) :
    Option String :=
  (ds.find? (requestDeclaredBy name payload result rejection)).map (·.1)

abbrev _root_.Tazuna.Ir.ExternalRequestV.declaredBy {e : Ty} (r : ExternalRequestV T e) : String × (ExternalDeclaredV T) → Bool :=
  requestDeclaredBy r.handle r.payload r.result r.rejection

abbrev _root_.Tazuna.Ir.ExternalRequestV.ownerIn {e : Ty} (r : ExternalRequestV T e) : List (String × (ExternalDeclaredV T)) → Option String :=
  requestOwner r.handle r.payload r.result r.rejection

def _root_.Tazuna.Ir.RequestV.isExternal {e : Ty} : RequestV T e → Bool
  | .external _ => true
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

def fireKey {d e : Ty} (m : MachineV T d e) (data : d.den0 T) (now : Int) (k : m.key.den0 T) :
    List (Instance m) → Option (List (Instance m) × List (Requester T × RequestV T e))
  | [] => Option.none
  | i :: is =>
    if Ty.eqWith Dsl.base T m.key k i.key then
      match timerOf data i with
      | some (due, target) => if due ≤ now then some ((enter m data now i.key target).1 :: is,
          (enter m data now i.key target).2) else Option.none
      | Option.none => Option.none
    else (fireKey m data now k is).map fun x => (i :: x.1, x.2)

theorem fireKey_keys {d e : Ty} {m : MachineV T d e} {data : d.den0 T} {now : Int} {k : m.key.den0 T} :
    (l : List (Instance m)) → {x : List (Instance m) × List (Requester T × RequestV T e)} →
    fireKey m data now k l = some x → x.1.map (·.key) = l.map (·.key)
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

def fireIn {d e : Ty} (m : MachineV T d e) (data : d.den0 T) (now : Int) (k : m.key.den0 T) (insts : Instances m) :
    Option (Instances m × List (Requester T × RequestV T e)) :=
  (fireKey m data now k insts.1).attach.map fun x =>
    (⟨x.1.1, keysUnique_of_keys (fireKey_keys insts.1 x.2) insts.2⟩, x.1.2)

def fireAt {d e : Ty} (data : d.den0 T) (now : Int) :
    {ms : List (MachineV T d e)} → (j : Fin ms.length) → (ms.get j).key.den0 T → Machines ms →
      Option (Machines ms × List (Requester T × RequestV T e))
  | _ :: _, ⟨0, _⟩, k, .cons insts rest => (fireIn _ data now k insts).map fun x => (.cons x.1 rest, x.2)
  | _ :: _, ⟨j + 1, h⟩, k, .cons insts rest =>
    (fireAt data now ⟨j, Nat.lt_of_succ_lt_succ h⟩ k rest).map fun y => (.cons insts y.1, y.2)

abbrev Stays (now time d : Int) : Prop := time ≤ d ∨ time = now

def timely (s : State v) (time : Int) : Bool :=
  s.machines.toSigma.all fun ⟨m, insts⟩ => match m.bound with
    | some b => insts.1.all fun i => match timerOf s.data i with
      | some (d, _) => decide (Stays s.now time (d + b))
      | none => true
    | none => true

def timelyAt (s : State v) : Input v → Bool
  | .clock advance => timely s (s.now + advance)
  | .command .. | .query .. | .response .. | .event .. | .timer _ => true

theorem timely_now (s : State v) : timely s s.now = true := by
  unfold timely
  refine List.all_eq_true.2 fun ⟨m, insts⟩ _ => ?_
  dsimp only
  split
  · refine List.all_eq_true.2 fun i _ => ?_
    split
    · exact decide_eq_true (.inr rfl)
    · rfl
  · rfl

def fire (s : State v) : Option (TimerRef v) → Option (State v × List (Requester T × RequestV T v.event))
  | none => some (s, [])
  | some t => (fireAt s.data s.now t.machine t.key s.machines).map fun x => ({ s with machines := x.1 }, x.2)

def ownCommand (name : HandleName) (i j : Ty) :
    Option ((x : OwnCommandV T v.data v.event) ×' (x ∈ v.ownCommands ∧ i = x.payload ∧ j = x.rejection)) :=
  v.ownCommands.attach.findSome? fun ⟨x, hx⟩ => if x.handle == name then
    match Ty.same i x.payload, Ty.same j x.rejection with
    | some ⟨hi⟩, some ⟨hj⟩ => some ⟨x, hx, hi, hj⟩
    | _, _ => none
  else none

def ownQuery (name : HandleName) (i o : Ty) :
    Option ((x : OwnQueryV T v.data) ×' (x ∈ v.ownQueries ∧ i = x.payload ∧ o = x.result)) :=
  v.ownQueries.attach.findSome? fun ⟨x, hx⟩ => if x.handle == name then
    match Ty.same i x.payload, Ty.same o x.result with
    | some ⟨hi⟩, some ⟨ho⟩ => some ⟨x, hx, hi, ho⟩
    | _, _ => none
  else none

/-- An own request the service runs: an own command or own query of the service of that name and types. -/
def _root_.Tazuna.Ir.OwnOk (v : ServiceV T) : OwnRequestV T v.event → Prop
  | .command n i j _ _ _ => (ownCommand (v := v) n i j).isSome
  | .query n i o _ _ _ => (ownQuery (v := v) n i o).isSome

abbrev _root_.Tazuna.Ir.OwnSend (v : ServiceV T) := { o : OwnRequestV T v.event // OwnOk v o }

/-- A request the service starts: one to a handle an external declares, or an own request it runs. -/
def _root_.Tazuna.Ir.ReqOk (v : ServiceV T) : RequestV T v.event → Prop
  | .external r => (r.ownerIn v.declared).isSome
  | .own o => OwnOk v o

/-- Every request the service's reactions, machines and timers start is one it starts (`ReqOk`). Check proves it of a
service it passes (`runnable_of_checked`), and a step runs only on such a service, so it never meets a request no
external takes or an own request the service does not run. -/
class _root_.Tazuna.Ir.Runnable (v : ServiceV T) : Prop where
  react : ∀ (s : State v) ev, ∀ x ∈ (react s ev).2, ReqOk v x.2
  fire : ∀ (s : State v) t r, fire s t = some r → ∀ x ∈ r.2, ReqOk v x.2

structure Acc (v : ServiceV T) where
  state : State v
  events : List (v.event.den0 T) := []
  out : Bag (OutLine T) := []
  out_lt : ∀ o ∈ out, o.id < state.nextId := by simp
  own : List (OwnSend v) := []

/-- `a` with the request `r` from `snd` pending to the external `x`, and its line out. -/
def Acc.request (a : Acc v) (snd : Requester T) (x : String) (r : ExternalRequestV T v.event) : Acc v :=
  { a with state := { a.state with pending := a.state.pending ++ [⟨a.state.nextId, snd, x, r⟩],
                                   nextId := a.state.nextId + 1,
                                   pending_lt := lt_succ_of_append a.state.pending_lt rfl,
                                   pending_nodup := nodup_of_append a.state.pending_nodup a.state.pending_lt
                                     (by simp) (by simp) },
           out := a.out ++ [⟨a.state.nextId, x, r.name, ⟨r.payload, r.value⟩⟩],
           out_lt := lt_succ_of_append a.out_lt rfl }

/-- Starts requests in order: an external one waits as pending to the external that declares it, and an own request joins the
back of the queue. -/
def start (a : Acc v) : (reqs : List (Requester T × RequestV T v.event)) → (∀ x ∈ reqs, ReqOk v x.2) → Acc v
  | [], _ => a
  | (snd, .external r) :: reqs, h =>
    start (a.request snd ((r.ownerIn v.declared).get (h _ List.mem_cons_self)) r) reqs
      fun y hy => h y (List.mem_cons_of_mem _ hy)
  | (_, .own o) :: reqs, h =>
    start { a with own := a.own ++ [⟨o, h _ List.mem_cons_self⟩] } reqs fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- `a` with the event `ev` applied, and the requests its reaction starts: the data and machines it moves to, and the
event among the step's. -/
def Acc.applied (a : Acc v) (ev : v.event.den0 T) : Acc v × List (Requester T × RequestV T v.event) :=
  let r := react a.state ev
  ({ a with state := r.1, events := a.events ++ [ev] }, r.2)

def applyEvents [Runnable v] (a : Acc v) (events : List (v.event.den0 T)) : Acc v :=
  events.foldl (fun a ev => let r := a.applied ev; start r.1 r.2 (Runnable.react a.state ev)) a

@[simp] theorem applyEvents_nil [Runnable v] (a : Acc v) : applyEvents a [] = a := rfl

theorem applyEvents_cons [Runnable v] (a : Acc v) (ev : v.event.den0 T) (evs : List (v.event.den0 T)) :
    applyEvents a (ev :: evs) = applyEvents (start (a.applied ev).1 (react a.state ev).2 (Runnable.react a.state ev)) evs :=
  rfl

def ctx {d i c : Ty} (s : State v) (data : d.den0 T) (caller : c.den0 T) (payload : i.den0 T) :
    (Ty.commandContext d c i).den0 T :=
  .inl (data, caller, payload, s.now, s.fresh, ())

def ownCtx {d i : Ty} (s : State v) (data : d.den0 T) (payload : i.den0 T) : (Ty.ownCommandContext d i).den0 T :=
  .inl (data, payload, s.now, s.fresh, ())

def queryContext {d i c : Ty} (s : State v) (data : d.den0 T) (caller : c.den0 T) (payload : i.den0 T) :
    (Ty.queryContext d c i).den0 T :=
  .inl (data, caller, payload, s.now, ())

def ownQueryContext {d i : Ty} (s : State v) (data : d.den0 T) (payload : i.den0 T) : (Ty.ownQueryContext d i).den0 T :=
  .inl (data, payload, s.now, ())

def admit {i : Ty} (callers : { xs : List (v.caller.den0 T) // xs ≠ [] }) (validates : List (RuleV T i))
    (caller : v.caller.den0 T) (payload : i.den0 T) : Option Inadmissible :=
  if callers.1.any (Ty.eqWith Dsl.base T v.caller caller) then
    match broken (rulesAt validates payload) with
    | [] => none
    | r :: rs => some (.rules (r :: rs))
  else some .callers

/-- The rules of `validates` the payload breaks, if any: what an own request is judged by. -/
def rulesBroken {i : Ty} (validates : List (RuleV T i)) (payload : i.den0 T) : Option (List String) :=
  match broken (rulesAt validates payload) with
  | [] => none
  | r :: rs => some (r :: rs)

/-- What a command's `ensures` rules see: its context and the data after its events. -/
def afterCtx {d i : Ty} : {s : Side} → (s.commandContext d i).den0 T → d.den0 T → (s.after d i).den0 T
  | .outside _, cx, data => .inl (cx, data, ())
  | .own, cx, data => .inl (cx, data, ())

def okNil {j : Ty} : (Ty.result Ty.nil j).den0 T := .inl (.inl (), ())

/-- How a command an admission passed ends, short of a fault. -/
inductive Ran (v : ServiceV T) (j : Ty) where
  | rejected (a : Acc v) (rejection : j.den0 T)
  | accepted (a : Acc v)

/-- Runs a command on the context its admission built: from outside `admit` passed, from the service itself
`rulesBroken`. -/
def execCommand [Runnable v] {side : Side} (a : Acc v) (x : CommandEntry T v.data v.event side)
    (cx : (side.commandContext v.data x.payload).den0 T) :
    Except Fault (Ran v x.rejection) :=
  let a := { a with state := { a.state with fresh := a.state.fresh + 1 } }
  match x.decide.fn (cx, ()) with
  | .inl (events, ()) =>
    let a := applyEvents a events
    match broken (rulesAt x.ensures (afterCtx cx a.state.data)) with
    | n :: ns => .error (.ensures x.name (n :: ns))
    | [] => .ok (.accepted a)
  | .inr (.inl (j, ())) => .ok (.rejected a j)

def execQuery (s : State v) (x : QueryV T v.data v.caller) (caller : v.caller.den0 T) (payload : x.payload.den0 T) :
    Except Inadmissible (x.result.den0 T) :=
  match admit x.callers x.validates caller payload with
  | some w => .error w
  | none => .ok (x.resolve.fn (queryContext s s.data caller payload, ()))

/-- Runs the service's own command: its rules alone judge the payload. -/
def runCommand [Runnable v] (a : Acc v) (x : OwnCommandV T v.data v.event) (payload : x.payload.den0 T)
    (onResponse : Fun T (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))) : Except Fault (Acc v) :=
  match rulesBroken x.validates payload with
  | some rs => .error (.invalidOwnRequest x.name rs)
  | none => do
    match ← execCommand a x (ownCtx a.state a.state.data payload) with
    | .accepted a => .ok (applyEvents a (onResponse.fn (okNil, ())))
    | .rejected a j => .ok (applyEvents a (onResponse.fn (.inr (.inl (j, ())), ())))

/-- Runs the service's own query, judged by its rules alone as `runCommand` is. -/
def runQuery [Runnable v] (a : Acc v) (x : OwnQueryV T v.data) (payload : x.payload.den0 T)
    (onResponse : Fun T (Ty.fn [x.result] (.list v.event))) : Except Fault (Acc v) :=
  match rulesBroken x.validates payload with
  | some rs => .error (.invalidOwnRequest x.name rs)
  | none => .ok (applyEvents a (onResponse.fn (x.resolve.fn (ownQueryContext a.state a.state.data payload, ()), ())))

/-- Runs an own request on the command or query it names, which `OwnOk` says the service has. -/
def runOwn [Runnable v] (a : Acc v) : OwnSend v → Except Fault (Acc v)
  | ⟨.command name i j value onResponse _, h⟩ =>
    match (ownCommand (v := v) name i j).get h with
    | ⟨x, _, hi, hj⟩ => runCommand a x (cast (congrArg (Ty.den0 T) hi) value) (hj ▸ onResponse)
  | ⟨.query name i o value onResponse _, h⟩ =>
    match (ownQuery (v := v) name i o).get h with
    | ⟨x, _, hi, ho⟩ => runQuery a x (cast (congrArg (Ty.den0 T) hi) value) (ho ▸ onResponse)

/-- Own requests run first in, first out: the queue's head runs first, and an own request's events start their requests
behind every one already waiting (`start`). -/
def settle [Runnable v] (fuel : Nat) (a : Acc v) : Except Fault (Acc v) :=
  match a.own, fuel with
  | [], _ => .ok a
  | _ :: _, 0 => .error .cascadeLimit
  | req :: rest, f + 1 => runOwn { a with own := rest } req >>= settle f

theorem settle_keeps [Runnable v] (P : Acc v → Prop)
    (h : ∀ a req rest, a.own = req :: rest → P a → ∀ b, runOwn { a with own := rest } req = .ok b → P b) :
    (fuel : Nat) → (a : Acc v) → P a → ∀ b, settle fuel a = .ok b → P b
  | fuel, a, ha, b, hb => by
    unfold settle at hb
    split at hb
    · cases hb; exact ha
    · cases hb
    · rename_i e rest f hown
      simp only [bind, Except.bind] at hb
      split at hb
      · cases hb
      · rename_i a1 h1
        exact settle_keeps P h f a1 (h a e rest hown ha a1 h1) b hb

def ended (s0 : State v) : Except Fault (Acc v) → Stepped v
  | .error f => ⟨s0, .halted (.fault f), [], []⟩
  | .ok a => match invariants a.state with
    | b :: bs => ⟨s0, .halted (.fault (.invariant (b :: bs))), [], []⟩
    | [] => ⟨a.state, .accepted, a.events, a.out⟩

def finish [Runnable v] (s0 : State v) (a : Acc v) : Stepped v := ended s0 (settle v.cascadeLimit a)

inductive Begun (v : ServiceV T) where
  | done (h : Halt T)
  | cascade (a : Acc v)

/-- A clock step: time moves to `time`, unless a timer would then wait past its bound, and there `t`'s timer fires,
where `t` names one. An input is one of its two uses: `clock` moves time and fires none, and `timer` fires one where
time is. -/
def tick [Runnable v] (s : State v) (time : Int) (t : Option (TimerRef v)) : Begun v :=
  if timely s time then
    match hf : fire { s with now := time } t with
    | none => .done (.notEnabled .timerNotDue)
    | some (s', reqs) => .cascade (start { state := s' } reqs (Runnable.fire _ _ _ hf))
  else .done (.notEnabled .timerLate)

def begin [Runnable v] (s : State v) : Input v → Begun v
  | .command i caller payload =>
    let c := v.commands.get i
    match admit c.callers c.validates caller payload with
    | some w => .done (.invalid w)
    | none =>
    match execCommand { state := s } c (ctx s s.data caller payload) with
    | .ok (.rejected _ j) => .done (.rejected ⟨c.rejection, j⟩)
    | .error f => .done (.fault f)
    | .ok (.accepted a) => .cascade a
  | .query i caller payload =>
    let q := v.queries.get i
    match execQuery s q caller payload with
    | .error w => .done (.invalid w)
    | .ok o => .done (.resolved ⟨q.result, o⟩)
  | .response to ⟨t, value⟩ =>
    match s.pending.find? (·.id == to) with
    | none => .done (.notEnabled .unmatched)
    | some p => match Ty.same t (responseTy p.request.result p.request.rejection) with
      | none => .done (.notEnabled .unmatched)
      | some ⟨h⟩ =>
        if p.request.holds (h ▸ value) then
          let s' := s.filterPending (·.id != to)
          .cascade (applyEvents { state := s' } (p.request.onResponse.fn (h ▸ value, ())))
        else .done (.notEnabled .responseBreaks)
  | .event i value => .cascade (applyEvents { state := s } [(v.subscriptions.get i).wrap.fn (value, ())])
  | .clock advance => tick s (s.now + advance) none
  | .timer t => tick s s.now (some t)

/-- How `tick` ends without a cascade: a timer would wait past its bound, or the timer named is not due. -/
def TickDone (s : State v) (time : Int) (t : Option (TimerRef v)) (h : Halt T) : Prop :=
  (timely s time = false ∧ h = .notEnabled .timerLate) ∨
  (timely s time = true ∧ fire { s with now := time } t = none ∧ h = .notEnabled .timerNotDue)

/-- The cascade `tick` starts: the requests of the timer that fired, none where `t` names none. -/
def TickStarts [Runnable v] (s : State v) (time : Int) (t : Option (TimerRef v)) (a : Acc v) : Prop :=
  ∃ s' reqs, timely s time = true ∧ ∃ hf : fire { s with now := time } t = some (s', reqs),
    start { state := s' } reqs (Runnable.fire _ _ _ hf) = a

theorem tick_done [Runnable v] {s : State v} {time : Int} {t : Option (TimerRef v)} {h : Halt T}
    (hb : tick s time t = .done h) : TickDone s time t h := by
  unfold tick at hb
  split at hb
  · rename_i htl
    split at hb
    · cases hb; rename_i hf; exact .inr ⟨htl, hf, rfl⟩
    · cases hb
  · cases hb; rename_i htl; exact .inl ⟨by simpa using htl, rfl⟩

theorem tick_cascade [Runnable v] {s : State v} {time : Int} {t : Option (TimerRef v)} {a : Acc v}
    (hb : tick s time t = .cascade a) : TickStarts s time t a := by
  unfold tick at hb
  split at hb
  · rename_i htl
    split at hb
    · cases hb
    · cases hb; rename_i s' reqs hf; exact ⟨s', reqs, htl, hf, rfl⟩
  · cases hb

theorem tick_late [Runnable v] {s : State v} {time : Int} (t : Option (TimerRef v)) (h : timely s time = false) :
    tick s time t = .done (.notEnabled .timerLate) := by
  simp [tick, h]

theorem tick_notDue [Runnable v] {s : State v} {time : Int} {t : Option (TimerRef v)} (h : timely s time = true)
    (hf : fire { s with now := time } t = none) : tick s time t = .done (.notEnabled .timerNotDue) := by
  simp only [tick, h, ite_true]
  split
  · rfl
  · rename_i e; rw [hf] at e; cases e

/-- The state a step that halts before its cascade leaves: the state it started from, but past the counter of a
rejected command, whose rejection may show an id its `decide` made. Every other halt shows no id the step made. -/
def haltState (s : State v) : Halt T → State v
  | .rejected _ => { s with fresh := s.fresh + 1 }
  | _ => s

def Begun.finish [Runnable v] (s0 : State v) : Begun v → Stepped v
  | .done h => ⟨haltState s0 h, .halted h, [], []⟩
  | .cascade a => Step.finish s0 a

@[simp] theorem Begun.finish_done [Runnable v] (s0 : State v) (h : Halt T) :
    (Begun.done h).finish s0 = ⟨haltState s0 h, .halted h, [], []⟩ :=
  rfl

@[simp] theorem Begun.finish_cascade [Runnable v] (s0 : State v) (a : Acc v) :
    (Begun.cascade a).finish s0 = Step.finish s0 a := rfl

def Begun.acc : Begun v → Option (Acc v)
  | .done _ => none
  | .cascade a => some a

end Step

variable {T : Program}

def step (v : ServiceV T) [Runnable v] (s : State v) (x : Input v) : Stepped v :=
  (Step.begin s x).finish s

namespace Step

variable {v : ServiceV T} [Runnable v]

@[elab_as_elim] theorem step_cases {motive : Stepped v → Prop} {s : State v} {x : Input v}
    (done : ∀ h, begin s x = .done h → motive ⟨haltState s h, .halted h, [], []⟩)
    (cascade : ∀ a, begin s x = .cascade a → motive (finish s a)) : motive (step v s x) := by
  simp only [step]
  cases hb : begin s x with
  | done h => exact done h hb
  | cascade a => exact cascade a hb

theorem done_inv {s : State v} {x : Input v} {h : Halt T} (hb : begin s x = .done h) :
    match x with
    | .command i caller payload =>
        (∃ w, h = .invalid w ∧
          admit (v.commands.get i).callers (v.commands.get i).validates caller payload = some w) ∨
        (∃ b j, h = .rejected ⟨(v.commands.get i).rejection, j⟩ ∧
          admit (v.commands.get i).callers (v.commands.get i).validates caller payload = none ∧
          execCommand { state := s } (v.commands.get i) (ctx s s.data caller payload) = .ok (.rejected b j)) ∨
        ∃ f, h = .fault f ∧ admit (v.commands.get i).callers (v.commands.get i).validates caller payload = none ∧
          execCommand { state := s } (v.commands.get i) (ctx s s.data caller payload) = .error f
    | .query i caller payload =>
        (∃ w, h = .invalid w ∧ execQuery s (v.queries.get i) caller payload = .error w) ∨
        ∃ o, h = .resolved ⟨(v.queries.get i).result, o⟩ ∧
          execQuery s (v.queries.get i) caller payload = .ok o
    | .response to ⟨t, value⟩ =>
        (h = .notEnabled .unmatched ∧ ∀ p, s.pending.find? (·.id == to) = some p →
          Ty.same t (responseTy p.request.result p.request.rejection) = none) ∨
        ∃ p : Pending T v.event, ∃ e : t = responseTy p.request.result p.request.rejection,
          s.pending.find? (·.id == to) = some p ∧ p.request.holds (e ▸ value) = false ∧
          h = .notEnabled .responseBreaks
    | .event .. => False
    | .clock advance => TickDone s (s.now + advance) none h
    | .timer t => TickDone s s.now (some t) h := by
  cases x with
  | command i caller payload =>
    simp only [begin] at hb
    split at hb
    · cases hb; rename_i he; exact .inl ⟨_, rfl, he⟩
    · rename_i hadm
      split at hb <;> cases hb <;> rename_i he
      · exact .inr (.inl ⟨_, _, rfl, hadm, he⟩)
      · exact .inr (.inr ⟨_, rfl, hadm, he⟩)
  | query i caller payload =>
    simp only [begin] at hb
    split at hb <;> cases hb <;> rename_i he
    · exact .inl ⟨_, rfl, he⟩
    · exact .inr ⟨_, rfl, he⟩
  | response to w =>
    obtain ⟨t, value⟩ := w
    simp only [begin] at hb
    split at hb
    · cases hb; rename_i hf; exact .inl ⟨rfl, fun p hp => by rw [hf] at hp; cases hp⟩
    · rename_i p hf
      split at hb
      · cases hb; rename_i hs; exact .inl ⟨rfl, fun p' hp => by rw [hf] at hp; cases hp; exact hs⟩
      · rename_i e _
        split at hb
        · cases hb
        · cases hb; rename_i hbr; exact .inr ⟨p, e, hf, by simpa using hbr, rfl⟩
  | event => simp only [begin] at hb; cases hb
  | clock advance => exact tick_done hb
  | timer t => exact tick_done hb

def Starts [Runnable v] (s : State v) : Input v → Acc v → Prop
  | .command i caller payload, a =>
      admit (v.commands.get i).callers (v.commands.get i).validates caller payload = none ∧
      execCommand { state := s } (v.commands.get i) (ctx s s.data caller payload) = .ok (.accepted a)
  | .query .., _ => False
  | .response to ⟨t, value⟩, a => ∃ p : Pending T v.event, ∃ e : t = responseTy p.request.result p.request.rejection,
      s.pending.find? (·.id == to) = some p ∧ p.request.holds (e ▸ value) = true ∧
      applyEvents { state := s.filterPending (·.id != to) }
        (p.request.onResponse.fn (e ▸ value, ())) = a
  | .event i value, a => applyEvents { state := s } [(v.subscriptions.get i).wrap.fn (value, ())] = a
  | .clock advance, a => TickStarts s (s.now + advance) none a
  | .timer t, a => TickStarts s s.now (some t) a

theorem cascade_inv {s : State v} {x : Input v} {a : Acc v}
    (h : begin s x = .cascade a) : Starts s x a := by
  cases x with
  | command i caller payload =>
    simp only [begin] at h
    split at h
    · cases h
    · rename_i hadm
      split at h <;> cases h; rename_i he; exact ⟨hadm, he⟩
  | query i caller payload => simp only [begin] at h; split at h <;> cases h
  | response to w =>
    obtain ⟨t, value⟩ := w
    simp only [begin] at h
    split at h
    · cases h
    · rename_i p hf
      split at h
      · cases h
      · rename_i e _
        split at h
        · cases h; rename_i hb; exact ⟨p, e, hf, hb, rfl⟩
        · cases h
  | event => simp only [begin] at h; cases h; rfl
  | clock advance => exact tick_cascade h
  | timer t => exact tick_cascade h

abbrev begins (s : State v) (x : Input v) : Option (Acc v) := (begin s x).acc

theorem begins_inv {s : State v} {x : Input v} {a : Acc v} (h : begins s x = some a) : Starts s x a := by
  simp only [begins] at h
  cases hb : begin s x with
  | done _ => simp [hb, Begun.acc] at h
  | cascade e =>
    obtain rfl : e = a := by simpa [hb, Begun.acc] using h
    exact cascade_inv hb

theorem begins_of_cascade {s : State v} {x : Input v} {a : Acc v}
    (h : begin s x = .cascade a) : begins s x = some a := by
  simp [begins, h, Begun.acc]

theorem step_done {s : State v} {x : Input v} {h : Halt T} (hb : begin s x = .done h) :
    step v s x = ⟨haltState s h, .halted h, [], []⟩ := by
  simp only [step, hb, Begun.finish_done]

theorem query_done (s : State v) (i : Fin v.queries.length) (caller : v.caller.den0 T)
    (payload : (v.queries.get i).payload.den0 T) : ∃ h, begin s (.query i caller payload) = .done h ∧
      step v s (.query i caller payload) = ⟨s, .halted h, [], []⟩ := by
  have : ∃ h, begin s (.query i caller payload) = .done h := by simp only [begin]; split <;> exact ⟨_, rfl⟩
  obtain ⟨h, hb⟩ := this
  refine ⟨h, hb, ?_⟩
  rw [step_done hb]
  obtain ⟨w, rfl, -⟩ | ⟨o, rfl, -⟩ := done_inv hb <;> rfl

theorem step_unmatched {s : State v} {to : Nat} {t : Ty} {value : t.den0 T}
    (h : ∀ p, s.pending.find? (·.id == to) = some p → Ty.same t (responseTy p.request.result p.request.rejection) = none) :
    step v s (.response to ⟨t, value⟩) = ⟨s, .halted (.notEnabled .unmatched), [], []⟩ := by
  cases hf : s.pending.find? (·.id == to) with
  | none => simp only [step, begin, hf, Begun.finish_done, haltState]
  | some p => simp only [step, begin, hf, h p hf, Begun.finish_done, haltState]

theorem step_timerLate {s : State v} {advance : Nat} (h : timely s (s.now + advance) = false) :
    step v s (.clock advance) = ⟨s, .halted (.notEnabled .timerLate), [], []⟩ := by
  simp only [step, begin, tick_late none h, Begun.finish_done, haltState]

theorem step_timerNotDue {s : State v} {t : TimerRef v} (hf : fire s (some t) = none) :
    step v s (.timer t) = ⟨s, .halted (.notEnabled .timerNotDue), [], []⟩ := by
  simp only [step, begin, tick_notDue (timely_now s) hf, Begun.finish_done, haltState]

theorem finish_outcome (s0 : State v) (a : Acc v) :
    (finish s0 a).outcome = .accepted ∨ ∃ f, (finish s0 a).outcome = .halted (.fault f) := by
  unfold finish ended
  split
  · exact .inr ⟨_, rfl⟩
  · split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl

theorem finish_quiet (s0 : State v) (a : Acc v) (h : (finish s0 a).outcome ≠ .accepted) :
    (finish s0 a).events = [] ∧ (finish s0 a).out = [] := by
  unfold finish ended at h ⊢
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · rename_i hs _ hi; simp [hs, hi] at h

theorem step_quiet {s : State v} {x : Input v} (h : (step v s x).outcome ≠ .accepted) :
    (step v s x).events = [] ∧ (step v s x).out = [] := by
  revert h
  exact step_cases (fun _ _ _ => ⟨rfl, rfl⟩) (fun a _ h => finish_quiet _ a h)

theorem step_keeps (P : State v → Prop) {s : State v} {x : Input v} (hs : P s) (hf : P { s with fresh := s.fresh + 1 })
    (hfin : ∀ s0 a, P s0 → begin s x = .cascade a → P (finish s0 a).state) :
    P (step v s x).state :=
  step_cases (motive := fun r => P r.state) (fun h _ => by cases h <;> first | exact hs | exact hf) (fun a h => hfin _ a hs h)

theorem runOwn_cases {a b : Acc v} {req : OwnRequestV T v.event} {ho : OwnOk v req} (h : runOwn a ⟨req, ho⟩ = .ok b) :
    (∃ x ∈ v.ownCommands, ∃ name value onResponse,
      (∃ hc, req = .command name x.payload x.rejection value onResponse hc) ∧ runCommand a x value onResponse = .ok b) ∨
    ∃ x ∈ v.ownQueries, ∃ name value onResponse,
      (∃ hc, req = .query name x.payload x.result value onResponse hc) ∧
      runQuery a x value onResponse = .ok b := by
  cases req with
  | command name i j value onResponse hc =>
    revert h
    dsimp only [runOwn]
    generalize (ownCommand (v := v) name i j).get ho = y
    obtain ⟨x, hmem, hi, hj⟩ := y
    subst hi hj
    exact fun h => .inl ⟨x, hmem, name, value, onResponse, ⟨hc, rfl⟩, h⟩
  | query name i o value onResponse hc =>
    revert h
    dsimp only [runOwn]
    generalize (ownQuery (v := v) name i o).get ho = y
    obtain ⟨x, hmem, hi, hoo⟩ := y
    subst hi hoo
    exact fun h => .inr ⟨x, hmem, name, value, onResponse, ⟨hc, rfl⟩, h⟩

end Step

def run (v : ServiceV T) [Runnable v] : State v → List (Input v) → State v × List (Stepped v)
  | s, [] => (s, [])
  | s, i :: is =>
    let r := step v s i
    let (s', rest) := run v r.state is
    (s', r :: rest)

/-- Whether the input is an event line, whose first event is the one the subscription's `wrap` makes of its value. -/
def _root_.Tazuna.Ir.Input.wraps {v : ServiceV T} : Input v → Bool
  | .event .. => true
  | .command .. | .query .. | .response .. | .clock .. | .timer .. => false

/-- The events of a step with the input that the step writes as out lines: all but the one an event line's `wrap`
makes, which follows from the spec and the line. -/
def _root_.Tazuna.Ir.Input.shownEvents {v : ServiceV T} (x : Input v) (evs : List (v.event.den0 T)) : List (v.event.den0 T) :=
  if x.wraps then evs.drop 1 else evs

@[simp] theorem _root_.Tazuna.Ir.Input.shownEvents_nil {v : ServiceV T} (x : Input v) : x.shownEvents [] = [] := by
  unfold Input.shownEvents; split <;> rfl

theorem _root_.Tazuna.Ir.Input.shownEvents_sub {v : ServiceV T} (x : Input v) {evs : List (v.event.den0 T)} {ev : v.event.den0 T}
    (h : ev ∈ x.shownEvents evs) : ev ∈ evs := by
  unfold Input.shownEvents at h
  split at h
  · exact (List.drop_sublist 1 evs).subset h
  · exact h

end Tazuna.Ir
