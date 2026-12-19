import Tazuna.Cli.Check
import Tazuna.Cli.Command
import Tazuna.Cli.Pool
import Tazuna.Trace.Run
import Tazuna.Smt.Prove
import Tazuna.Semantics.After
import Tazuna.Smt.ServiceLayout
import Tazuna.Smt.Dead
import Tazuna.Smt.DeadlineStepThm
import Tazuna.Semantics.TargetsCover
import Tazuna.Ir.Content
import Tazuna.Ir.SurfaceThm
import Tazuna.Smt.FaultVerdict
import Tazuna.Smt.DeadlineVerdict
import Tazuna.Semantics.FaultCover
import Tazuna.Cli.ProveRead

namespace Tazuna.Cli

variable {T : Ir.TypeTable}

open Trace (Wire)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

abbrev Show := StateM PartialBinding

-- A request id by the name the entry's out lines give it, r1 for the first the entry shows (`PartialBinding.wire`).
def requestIdWire (n : Nat) : Show CanonicalWire := modifyGet fun b => let (b, w) := b.wire n; (.str w, b)

def wireOf (t : Ty) (he : t.encodes T = true) (x : t.den0 T) : Show CanonicalWire :=
  modifyGet fun b => (⟨(b.enc he x).2, enc_canonical _ t x _ (b.enc_wire he x).2⟩, (b.enc he x).1)

theorem mapM_keys {σ α γ : Type} (key : α → String) (f : α → StateM σ (String × γ))
    (hf : ∀ a s, ((f a).run s).1.1 = key a) : ∀ (xs : List α) (s : σ), ((xs.mapM f).run s).1.map (·.1) = xs.map key
  | [], _ => rfl
  | x :: xs, s => by
    have := mapM_keys key f hf xs ((f x).run s).2
    simp only [List.mapM_cons, StateT.run_bind, StateT.run_pure, List.map_cons] at this ⊢
    rw [← hf x s, ← this]; rfl

def machineWire {d e : Ty} (x : (m : MachineV T d e) × Instances m)
    (he : x.1.key.encodes T = true ∧ x.1.state.encodes T = true) : Show (String × CanonicalWire) := do
  let is ← x.2.1.mapM fun i => do
    pure (CanonicalWire.obj [("key", ← wireOf x.1.key he.1 i.key), ("state", ← wireOf x.1.state he.2 i.state)]
      (by simp))
  pure (x.1.name, .arr is)

/-- The machines' instances keyed by machine, whose names the service gives once each (`Checked.machineNames`). -/
def machinesWire {v : ServiceV T} (hm : (v.machines.map (·.name)).Nodup)
    (he : ∀ m ∈ v.machines, m.key.encodes T = true ∧ m.state.encodes T = true) (ms : Machines v.machines) :
    Show CanonicalWire :=
  let f (x : {x // x ∈ ms.toSigma}) := machineWire x.1 (he x.1.1 (ms.mem_toSigma x.2))
  fun st => match h : (ms.toSigma.attach.mapM f).run st with
    | (kvs, st') => (CanonicalWire.obj kvs (by
        have := mapM_keys (fun x => x.1.1.name) f (fun _ _ => rfl) ms.toSigma.attach st
        rw [h] at this
        rw [this]
        have := congrArg (List.map (·.name)) (PerMachine.toSigma_fst ms)
        simp only [List.map_map, Function.comp_def] at this
        simp only [List.map_attach_eq_pmap, List.pmap_eq_map, this]
        exact hm), st')

/-- The state `s` as prove writes it: each value has a wire form, the state types' by the checked service, the pending
requests' payloads by their shapes. -/
def stateWire {P : List (AnySite T)} {v : ServiceV T} (chk : Checked P v) (s : State v) (hinv : PendingInv P s) :
    Show CanonicalWire := do
  let data ← wireOf v.data chk.storedWire.1 s.data
  let machines ← machinesWire chk.machineNames (fun m hm => ⟨wire_encodes chk (by
      simp only [ServiceIn.wireTys]; exact List.mem_append_right _ (List.mem_map_of_mem hm)),
    chk.storedWire.2 m hm⟩) s.machines
  let pending ← s.pending.attach.mapM fun ⟨p, hp⟩ => do
    pure (CanonicalWire.obj [("id", ← requestIdWire p.id), ("external", .str p.external), ("name", .str p.request.name),
      ("payload", ← wireOf p.request.payload (wire_encodes chk (atShapes_tys (hinv.shaped p hp)).1) p.request.value)]
      (by simp))
  pure (CanonicalWire.obj [("data", data), ("machines", machines), ("pending", .arr pending),
    ("now", .num s.now), ("fresh", .num s.fresh), ("nextId", .num s.nextId)] (by simp))

/-- A question about one input kind's step of the service `v`: about the step alone, or about one target, a deadline
by its place in `v.deadlines`. -/
inductive KindQuestion (v : ServiceV T) where
  | bounds
  | fault (g : FaultTarget)
  | deadlineBounds (j : Fin v.deadlines.length)
  | deadline (j : Fin v.deadlines.length)
deriving DecidableEq

/-- What a target's lines read of the service `v` for it: a deadline target's deadline, by its place in
`v.deadlines`. -/
@[reducible] def Target.Objects (v : ServiceV T) : Target → Type
  | .deadline n => {j : Fin v.deadlines.length // v.deadlines[j].name = n}
  | _ => Unit

/-- A target of the service `v` with what its lines read of `v` for it. -/
structure Aimed (v : ServiceV T) where
  target : Target
  objects : target.Objects v

/-- The head of a line on the target with the id `id`: a deadline's carries the deadline's time limit. -/
def Aimed.aim {v : ServiceV T} (a : Aimed v) (id : String) : LineOf.Aim :=
  match a with
  | ⟨.deadline n, ⟨j, _⟩⟩ => ⟨v.name, .deadline n, v.deadlines[j].within, id⟩
  | ⟨t, _⟩ => ⟨v.name, t, 0, id⟩

theorem Aimed.aim_target {v : ServiceV T} (a : Aimed v) (id : String) : (a.aim id).target = a.target := by
  rcases a with ⟨_ | _ | _ | _, _⟩ <;> rfl

def Aimed.ofDeadline {v : ServiceV T} (j : Fin v.deadlines.length) : Aimed v := ⟨.deadline v.deadlines[j].name, ⟨j, rfl⟩⟩

def Options.keeps (o : Options) (service : ServiceV T) (target : Target) : Bool :=
  match o.only with
  | some p => p.isPrefixOf (targetId service target)
  | none => true

def Options.keeping (o : Options) (service : ServiceV T) : Only := ⟨o.keeps service⟩

/-- A target of the service `v` that prove judges by input kinds' proofs, or a pair of input kinds, which it leaves to
explore. -/
inductive Other (v : ServiceV T) where
  | fault (g : FaultTarget)
  | deadline (j : Fin v.deadlines.length)

def Other.aimed {v : ServiceV T} : Other v → Aimed v
  | .fault g => ⟨.fault g, ()⟩
  | .deadline j => .ofDeadline j

/-- The target question each input kind has a proof on: a fault or deadline target's. -/
def Other.question? {v : ServiceV T} : Other v → Option (KindQuestion v)
  | .fault g => some (.fault g)
  | .deadline j => some (.deadline j)

structure ServiceItems (c : CheckedSpec T) (sv : CheckedService c) where
  /-- The fault, deadline and pair targets; the behavior targets are `asked.behaviors`. -/
  others : List (Other sv.v)
  /-- Every target a fault of the service can break is one of them (`faultTargets_cover_runnable`). -/
  faults : ∀ g ∈ faultTargetsOf sv.v, .fault g ∈ others
  firing : List Assumed
  o : Only
  asked : ServiceAsked sv

/-- The service's targets: the behavior targets, then the others. -/
def ServiceItems.targets {c : CheckedSpec T} {sv : CheckedService c} (sc : ServiceItems c sv) : List (Aimed sv.v) :=
  sc.asked.behaviors.map (⟨.behavior ·.target, ()⟩) ++ sc.others.map (·.aimed)

def ServiceItems.questions {c : CheckedSpec T} {sv : CheckedService c} (sc : ServiceItems c sv) :
    List (KindQuestion sv.v) :=
  sc.others.filterMap (·.question?)

section
variable (solver : Solver) (c : CheckedSpec T) (v : ServiceV T)

def questionAnswerOf {α : Type} (sat : List (Nat × Val) → Except String (QuestionAnswer α)) :
    Smt.Answer → Except String (QuestionAnswer α)
  | .unsat => .ok .unsat
  | .sat vs => sat vs
  | .satNoLeanValue => .ok (.undecided (.unreadModel s!"a solver model {noLeanValue}"))
  | .solverUnknown cause => .ok (.undecided (.unknown cause))
  | .failed out => .error (solverFailed out)

-- No e2e case gets a model Lean cannot read (`KindInfo.e2e`); smt-check's surrogate check gets one from z3, and this is
-- the answer prove makes of it.
#guard match questionAnswerOf (α := Unit) (fun _ => .ok .unsat) .satNoLeanValue with
  | .ok (.undecided (.unreadModel g)) => g == s!"a solver model {noLeanValue}"
  | _ => false

/-- What a step leaves before its invariant check keeps the pending invariant. -/
theorem settled_inv {P : List (AnySite T)} {v : ServiceV T} [Runnable v] (hP : SitesUnique P) (hv : v.Reach P)
    {s : State v} (hs : PendingInv P s) {x : Input v} {a : Acc v} (h : Step.settled s x = some a) :
    PendingInv P a.state := by
  obtain ⟨a0, hb, hset⟩ := Option.bind_eq_some_iff.1 h
  exact settle_keeps (fun a => PendingInv P a.state)
    (fun a req rest _ ha b h => runOwn_inv hP hv { a with own := rest } ha req h) v.cascadeLimit a0
    (Step.begins_stepInv hP hv hs hb) a (by
      revert hset; cases settle v.cascadeLimit a0 <;> simp [Except.toOption])

/-- A step's counterexample, its input as the trace's in line of the step writes it (`Recording.inLine`). -/
def stepCex [Runnable v] (chk : Checked c.P v) (s : State v) (hinv : PendingInv c.P s) (x : Input v)
    (hm : (step v s x).outcome ≠ .halted (.notEnabled .unmatched)) : Show (LineOf.Cex T) := do
  let r := step v s x
  let st ← stateWire chk s hinv
  let rec0 : Recording v := { state := s, names := ← get }
  let i := rec0.inLine chk hinv x hm
  set i.names
  let inp : CanonicalWire := ⟨i.line.toWire, i.line.toWire_canonical (Recording.inLine_canonical chk rec0 hinv x hm)⟩
  let aft : r.outcome.settles = true → CanonicalWire ← match hs : Step.settled s x with
    | some a => (fun w _ => w) <$> stateWire chk a.state (settled_inv chk.sites chk.reach hinv hs)
    | none => pure fun h => absurd (settled_of_settles s x h) (by simp [hs])
  let o := outLines v (← get) x none r (step_writes chk hinv x none nofun)
  set o.1
  let outs := o.2.attach.map fun l => ⟨l.1.toWire, l.1.toWire_canonical (outLines_canonical v _ x none r _ l.1 l.2)⟩
  pure { state := st, input := inp, outcome := r.outcome, after := aft, out := outs }

/-- Why Lean's evaluation rejects a counterexample a solver model gives to a fault target's question: its state breaks
an invariant, or its step does not end in a fault the target names. -/
def ctiRejected [Runnable v] (g : FaultTarget) (s : State v) (x : Input v) : Option String :=
  if !(Step.invariants s).isEmpty then some "has a state whose invariants do not hold"
  else match (step v s x).outcome with
    | .halted (.fault f) =>
      if g.covers f then none else some s!"steps to {(Halt.fault (T := T) f).summary}, which the target does not name"
    | o => some s!"steps to {o.summary}, not to a fault"

theorem ctiRejected_matched [Runnable v] {g : FaultTarget} {s : State v} {x : Input v} (h : ctiRejected v g s x = none) :
    (step v s x).outcome ≠ .halted (.notEnabled .unmatched) := by
  intro hu
  simp only [ctiRejected, hu] at h
  split at h <;> cases h

theorem step_unmatched_quiet [Runnable v] {s : State v} {x : Input v}
    (h : (step v s x).outcome = .halted (.notEnabled .unmatched)) : (step v s x).events = [] ∧ (step v s x).state = s := by
  revert h
  refine step_cases (motive := fun r => r.outcome = .halted (.notEnabled .unmatched) → r.events = [] ∧ r.state = s)
    (fun _ _ hh => ?_) (fun a _ hh => ?_)
  · cases hh; exact ⟨rfl, rfl⟩
  · rcases finish_outcome s a with ho | ⟨f, ho⟩ <;> rw [ho] at hh <;> cases hh

/-- The answer for a solver model that Lean's evaluation rejects: it answers nothing, as a sat answer is not trusted. -/
def rejectedModel {α : Type} (why : String) : QuestionAnswer α :=
  .undecided (.unreadModel s!"a solver model {why}")

/-- What the answer to a step's question at `here` reads as: for a fault target's, a model's counterexample that Lean's
evaluation confirms. -/
def stepAnswer [Runnable v] (chk : Checked c.P v) (L : Layout) {lf : LayoutFacts v} (senv : ServiceEnv L c.P v lf) (hc : v.caller.isStructureFree T = true)
    (here : InputStep) : (q : Question L v lf senv.nT) → Smt.Answer → Except String (QuestionAnswer (StepShown (T := T) q.target))
  | ⟨inp, none, _, _⟩ => questionAnswerOf fun vs =>
    let M := modelOf vs
    let (S, st) := SymState.vars (L := L) (v := v) 0 Interning.empty
    match S.decode st.tab M L lf, inp.decode M L hc with
    | some _, some _ => .ok (.model ())
    -- Unreachable while the solver answers as SMT-LIB says (`questions_decode`).
    | _, _ => .error s!"a model of {here.text} does not decode"
  | ⟨inp, some g, _, _⟩ => questionAnswerOf fun vs =>
    let M := modelOf vs
    let (S, st) := SymState.vars (L := L) (v := v) 0 Interning.empty
    match hS : S.decode st.tab M L lf, inp.decode M L hc with
    | some s, some x => match hr : ctiRejected v g s x with
      | some why => .ok (rejectedModel why)
      | none => .ok (.model ((stepCex c v chk s (decode_inv chk.reach hS) x (ctiRejected_matched v hr)).run' {}))
    | _, _ => .error s!"a model of {here.text} does not decode"

def deadlineAnswer [Runnable v] (chk : Checked c.P v) (L : Layout) {lf : LayoutFacts v} (senv : ServiceEnv L c.P v lf) (hc : v.caller.isStructureFree T = true)
    (deadline : DeadlineV T Nat v.data v.event) (here : InputStep) (inp : SymInput L v lf senv.nT) :
    Smt.Answer → Except String (QuestionAnswer (DeadlineShown T)) :=
  questionAnswerOf fun vs =>
    let M := modelOf vs
    let (S, st) := SymState.vars (L := L) (v := v) 0 Interning.empty
    match hS : S.decode st.tab M L lf, inp.decode M L hc,
        decodeV (T := T) L v.event (M.vars (trigVar inp)) with
    | some s, some x, some tr =>
      let tr := Ty.down _ v.event_isStructureFree tr
      match hb : deadline.breaks s x tr with
      | [] => .ok (rejectedModel "breaks no part of the deadline")
      | b :: bs =>
        let hm := fun h => nomatch hb.symm.trans (deadline.breaks_quiet tr (step_unmatched_quiet v h).1
          (by rw [(step_unmatched_quiet v h).2]) (by rw [(step_unmatched_quiet v h).2]))
        let shown : Show ((LineOf.Cex T) × CanonicalWire) := do
          let cex ← stepCex c v chk s (decode_inv chk.reach hS) x hm
          let trw ← wireOf v.event (wire_encodes chk (ServiceIn.wire_of_line (what := "event")
            (by simp [ServiceIn.lineTypes]))) tr
          pure (cex, trw)
        let (cex, trigger) := shown.run' {}
        .ok (.model (cex, if (b :: bs).any (·.waiting) then some trigger else none, b :: bs))
    | _, _, _ => .error s!"a model of {here.text} does not decode"

theorem map_mapIdx_attach {α β : Type} (l : List α) (f : Nat → {x // x ∈ l} → β) (g : β → α)
    (h : ∀ i x, g (f i x) = x.1) : (l.attach.mapIdx f).map g = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_mapIdx, h]

/-- Each prove step and its fault questions, in the steps' order. -/
def kindsOf (sv : CheckedService c) : List (KindAsked sv) :=
  (proveInputs sv.v sv.lf sv.senv.nT (stateWidth sv.v)).attach.mapIdx fun k ⟨inp, hinp⟩ =>
    let step := (inp.step? (responseStep sv.lf.shapes)).get (step?_of_proveInputs hinp)
    let a := stepAsk sv.L c.P sv.v sv.senv (c.checked sv.v sv.mem) sv.coded inp
    { inp, mem := hinp, index := k, step, place := inp.place (responseStep sv.lf.shapes), kind := inp.unsplitKind,
      kind_eq := rfl,
      ask := ⟨a, rfl⟩, qs := ⟨questionsOf sv.L c.P sv.v sv.senv inp a, rfl⟩ }

theorem map_mapFinIdx_fst {α β : Type} (l : List α) (f : (i : Nat) → α → i < l.length → β) :
    (l.mapFinIdx fun i x h => (x, f i x h)).map Prod.fst = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem kindsOf_inputs (sv : CheckedService c) :
    (kindsOf c sv).map (·.inp) = proveInputs sv.v sv.lf sv.senv.nT (stateWidth sv.v) :=
  map_mapIdx_attach _ _ _ fun _ _ => rfl

/-- One deadline's questions at each input kind whose step encodes. -/
def deadlineKinds (sv : CheckedService c) (kas : List (KindAsked sv))
    (hk : kas.map (·.inp) = proveInputs sv.v sv.lf sv.senv.nT (stateWidth sv.v))
    (deadline : DeadlineV T Nat sv.v.data sv.v.event) (dc : DeadlineCode sv.L sv.senv.tys.data sv.senv.tys.event deadline)
    (hdc : dc.Ok sv.senv.tab) : DeadlineKinds sv :=
  { deadline,
    asks := kas.map fun ka =>
      { inp := ka.inp, index := ka.index, step := ka.step, place := ka.place, kind := ka.kind, kind_eq := ka.kind_eq,
        qs := ⟨_, dc, hdc, (deadlineQuestions_ask sv.L (c.checked sv.v sv.mem) sv.coded sv.senv deadline dc hdc ka.inp
          ka.ask.1 ka.ask.2).symm⟩ },
    inputs := by rw [List.map_map]; exact hk }

/-- Each deadline's questions, in the deadlines' order, from the deadline's kept codes. -/
def deadlinesOf (sv : CheckedService c) (kas : List (KindAsked sv))
    (hk : kas.map (·.inp) = proveInputs sv.v sv.lf sv.senv.nT (stateWidth sv.v)) :
    {rks : List (DeadlineKinds sv) // rks.map (·.deadline) = sv.v.deadlines} :=
  ⟨sv.senv.code.deadlines.toSigma.attach.map fun ⟨⟨deadline, dc⟩, h⟩ =>
    deadlineKinds c sv kas hk deadline dc (sv.senv.ok.code.2.2.2.2.2.2.2 _ h), by
    rw [List.map_map]
    refine (List.map_congr_left (g := fun x => x.1.1) fun ⟨⟨_, _⟩, _⟩ _ => rfl).trans ?_
    rw [show (fun x : {x // x ∈ sv.senv.code.deadlines.toSigma} => x.1.1) = Sigma.fst ∘ Subtype.val from rfl,
      ← List.map_map, List.attach_map_subtype_val]
    exact PerItem.toSigma_fst _⟩

/-- One step's dead questions about each of the behavior targets `gs`, in their order. -/
structure KindShows (sv : CheckedService c) (gs : List BehaviorTarget) where
  ka : KindAsked sv
  shows : {xs : Array (Option TypedScript) // xs = (showsAsks sv.L c.P gs ka.inp ka.ask.1).toArray}

theorem KindShows.get {sv : CheckedService c} {gs : List BehaviorTarget} (r : KindShows c sv gs) {j : Nat}
    (hj : j < r.shows.1.size) : (showsAsks sv.L c.P gs r.ka.inp r.ka.ask.1)[j]? = some (r.shows.1[j]'hj) := by
  rcases r with ⟨ka, ⟨xs, e⟩⟩
  subst e
  simp

/-- Each behavior target with its dead questions, but a query's target's, which only a query's response shows. Each
step's questions about all the targets are made together (`showsAsks`). -/
def showsOf (sv : CheckedService c) (o : Only) (behaviors : List BehaviorTarget)
    (kas : List (KindAsked sv))
    (hk : kas.map (·.inp) = proveInputs sv.v sv.lf sv.senv.nT (stateWidth sv.v)) :
    List (BehaviorAsked sv) :=
  let rows : List (KindShows c sv behaviors) := kas.map fun ka =>
    ⟨ka, (showsAsks sv.L c.P behaviors ka.inp ka.ask.1).toArray, rfl⟩
  (List.finRange behaviors.length).map fun j =>
    let g := behaviors[j]
    if hq : g.byQuery = false then
      if o.keeps (.behavior g) then
        .asked ⟨behaviors, j.1, j.2, hq, rows.map fun r =>
            ⟨r.ka.inp, r.ka.ask, r.shows.1[j.1]'(by rw [r.shows.2]; simp [showsAsks_length]),
              KindShows.get c r (j := j.1) (by rw [r.shows.2]; simp [showsAsks_length])⟩,
          by simp only [List.map_map, Function.comp_def, rows]; exact hk⟩
      else .unasked g
    else .unasked g

def serviceItems (sv : CheckedService c) (o : Only) : ServiceItems c sv :=
  let v := sv.v
  let rules := ruleNamesOf v
  let behaviors := dedupBy (· == ·) (Tazuna.Ir.targets c.P v rules)
  let kinds := kindsOf c sv
  let deadlines := deadlinesOf c sv kinds (kindsOf_inputs c sv)
  let asked : ServiceAsked sv :=
    { kinds, inputs := kindsOf_inputs c sv, deadlines := deadlines.1, deadlines_deadline := deadlines.2,
      behaviors := showsOf c sv o behaviors kinds (kindsOf_inputs c sv) }
  let named : List FaultTarget := kinds.foldl (fun acc ka =>
    ka.qs.1.1.foldl (fun acc g => if acc.contains g then acc else acc ++ [g]) acc) []
  let declared := faultTargetsOf v
  let faults := declared ++ named.filter (!declared.contains ·)
  let others : List (Other v) := faults.map .fault ++ (List.finRange v.deadlines.length).map .deadline
  { others, o, asked
    faults := fun _ hg => List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ hg))
    firing := v.timerAssumptions }
end

/-- The prove steps that take inputs of the kind `K`: those whose `unsplitKind` is `K`'s, so each variant's line rests
on every step of the command, query, response or event. -/
abbrev Answered.Takes (r : Answered T) (K : InputKind) (inp : SymInput r.sv.L r.sv.v r.sv.lf r.sv.senv.nT) :
    Prop :=
  inp ∈ r.Kinds ∧ inp.unsplitKind = K.unsplit

/-- How far an input kind's proof on a target holds: at any depth, or within the bounds. -/
inductive KindHolds where
  | proved
  | withinBounds

/-- The facts the theorem of an input kind's proof on a target rests on: its verdict at every step that takes
inputs of the kind (`Answered.Takes`). -/
def Answered.KindBacked (r : Answered T) (K : InputKind) : KindQuestion r.sv.v → KindHolds → Prop
  | .fault g, .proved => inputsFit r.sv.L r.sv.lf = true ∧
    (∀ i ∈ r.Kinds, BoundObligation r.sv.L r.c.P r.sv.v (r.c.checked r.sv.v r.sv.mem) r.sv.senv r.sv.coded False i) ∧
    ∀ inp, r.Takes K inp → FaultObligation r.sv.L r.c.P r.sv.v (r.c.checked r.sv.v r.sv.mem) r.sv.senv r.sv.coded g False inp
  | .fault g, .withinBounds =>
    ∀ F, F → ∀ inp, r.Takes K inp → FaultObligation r.sv.L r.c.P r.sv.v (r.c.checked r.sv.v r.sv.mem) r.sv.senv r.sv.coded g F inp
  | .deadline j, .proved => inputsFit r.sv.L r.sv.lf = true ∧
    (∀ i ∈ r.Kinds, BoundObligation r.sv.L r.c.P r.sv.v (r.c.checked r.sv.v r.sv.mem) r.sv.senv r.sv.coded False i) ∧
    ∀ inp, r.Takes K inp → DeadlineObligation r.sv.L r.c.P (r.c.checked r.sv.v r.sv.mem) r.sv.senv r.sv.coded r.sv.v.deadlines[j] inp ∧
      DeadlineBoundUnsat r.sv.L r.c.P (r.c.checked r.sv.v r.sv.mem) r.sv.senv r.sv.coded r.sv.v.deadlines[j] inp
  | .deadline j, .withinBounds =>
    ∀ inp, r.Takes K inp → DeadlineObligation r.sv.L r.c.P (r.c.checked r.sv.v r.sv.mem) r.sv.senv r.sv.coded r.sv.v.deadlines[j] inp
  | _, _ => False

section
variable {r : Answered T}

theorem Answered.takes_of {K : InputKind} {s : State r.sv.v} {x : Input r.sv.v} (hk : inputKind r.sv.v s x = some K)
    {inp : SymInput r.sv.L r.sv.v r.sv.lf r.sv.senv.nT} (hm : inp ∈ r.Kinds) (hof : inp.OfKind (s.front x) x) :
    r.Takes K inp :=
  ⟨hm, ofKind_unsplit hm hof ((inputKind_front s x).trans hk)⟩

theorem Answered.faultProof_proved {K : InputKind} {g : FaultTarget} (h : r.KindBacked K (.fault g) .proved) (f : Fault)
    (hf : g.covers f = true) (firing : List Assumed) (unproved : List Target) (is : List (Input r.sv.v))
    (has : ∀ a ∈ targetAssumes firing unproved (.fault g), a.Holds (Step.State.init r.sv.v) is)
    (hib : ∀ y ∈ is, r.sv.L.written.input y = true) :
    Within r.sv.L r.sv.lf (run r.sv.v (Step.State.init r.sv.v) is).1 ∧
      ∀ x, r.sv.L.written.input x = true → inputKind r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x = some K →
        (step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x).outcome ≠ .halted (.fault f) := by
  obtain ⟨hin, hb, hq⟩ := h
  have hinit := r.sv.initHolds
  have chk := r.c.checked r.sv.v r.sv.mem
  have hvalid := targetAssumes_valid has
  obtain ⟨hinv, hsupp, hkeys, hheld⟩ := run_state chk (r.c.equivariant r.sv.v r.sv.mem) hinit is hvalid
  have hW := run_within chk (r.c.equivariant r.sv.v r.sv.mem) r.sv.senv hin hb hinit r.sv.init is hvalid hib
  refine ⟨hW, fun x hxb hk => ?_⟩
  rcases inputs_fit chk hin hW x hxb with hx | hu
  · obtain ⟨ivs, hivs⟩ := Option.isSome_iff_exists.1 hx
    rcases covered_front chk r.sv.senv hkeys hW x hivs with ⟨inp, hm, hof, hcov⟩ | hno
    · exact kind_fault chk r.sv.senv g f hf hinv hsupp hkeys hheld hW.2 x hxb inp
        ((hq inp (Answered.takes_of hk hm hof)).imp_right fun h => h.imp_right False.elim) hcov
    · exact hno.1 f
  · rw [hu]; exact fun h => nomatch h

theorem Answered.faultProof_within {K : InputKind} {g : FaultTarget} (h : r.KindBacked K (.fault g) .withinBounds)
    (f : Fault) (hf : g.covers f = true) (firing : List Assumed) (unproved : List Target) (is : List (Input r.sv.v))
    (has : ∀ a ∈ targetAssumes firing unproved (.fault g), a.Holds (Step.State.init r.sv.v) is) (x : Input r.sv.v)
    (hk : inputKind r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x = some K)
    (hfit : StepFits r.sv.L r.c.P r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x)
    (hs : Within r.sv.L r.sv.lf (run r.sv.v (Step.State.init r.sv.v) is).1)
    (hx : (inputVals r.sv.L (r.c.checked r.sv.v r.sv.mem).callerStructureFree x).isSome)
    (hxb : r.sv.L.written.input x = true) :
    (step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x).outcome ≠ .halted (.fault f) := by
  have hl := h
  have hinit := r.sv.initHolds
  have chk := r.c.checked r.sv.v r.sv.mem
  obtain ⟨hinv, hsupp, hkeys, hheld⟩ :=
    run_state chk (r.c.equivariant r.sv.v r.sv.mem) hinit is (targetAssumes_valid has)
  obtain ⟨ivs, hivs⟩ := Option.isSome_iff_exists.1 hx
  rcases covered_front chk r.sv.senv hkeys hs x hivs with ⟨inp, hm, hof, hcov⟩ | hno
  · exact kind_fault chk r.sv.senv g f hf hinv hsupp hkeys hheld hs.2 x hxb inp
      (hl _ hfit inp (Answered.takes_of hk hm hof)) hcov
  · exact hno.1 f

theorem Answered.deadlineProof_proved {K : InputKind} {j : Fin r.sv.v.deadlines.length}
    (h : r.KindBacked K (.deadline j) .proved) (firing : List Assumed) (unproved : List Target) :
    ∀ is,
      (∀ a ∈ targetAssumes firing unproved (.deadline r.sv.v.deadlines[j].name),
        a.Holds (Step.State.init r.sv.v) is) →
      (∀ y ∈ is, r.sv.L.written.input y = true) →
      Within r.sv.L r.sv.lf (run r.sv.v (Step.State.init r.sv.v) is).1 ∧
        ∀ x, r.sv.L.written.input x = true → inputKind r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x = some K →
          r.sv.v.deadlines[j].Keeps (instFitsAt r.sv.L.count r.sv.v.machines)
            (fun tr => (embedV (T := T) r.sv.L r.sv.v.event (Ty.up _ r.sv.v.event_isStructureFree tr)).isSome)
            (run r.sv.v (Step.State.init r.sv.v) is).1 x := by
  obtain ⟨hin, hb, hq⟩ := h
  have hinit := r.sv.initHolds
  intro is has hib
  have chk := r.c.checked r.sv.v r.sv.mem
  have hvalid := targetAssumes_valid has
  obtain ⟨hinv, hsupp, hkeys, hheld⟩ := run_state chk (r.c.equivariant r.sv.v r.sv.mem) hinit is hvalid
  have hW := run_within chk (r.c.equivariant r.sv.v r.sv.mem) r.sv.senv hin hb hinit r.sv.init is hvalid hib
  refine ⟨hW, fun x hxb hk => ?_⟩
  exact state_keeps chk r.sv.senv (fun inp hm hof => (hq inp (Answered.takes_of hk hm hof)).1) hinv hsupp hheld hkeys
    hW hxb (inputs_fit chk hin hW x hxb) (.inr fun inp hm _ => hb inp hm)
    (.inr fun inp hm hof => (hq inp (Answered.takes_of hk hm hof)).2)

theorem Answered.deadlineProof_within {K : InputKind} {j : Fin r.sv.v.deadlines.length}
    (h : r.KindBacked K (.deadline j) .withinBounds) (firing : List Assumed) (unproved : List Target) :
    ∀ (is : List (Input r.sv.v)),
      (∀ a ∈ targetAssumes firing unproved (.deadline r.sv.v.deadlines[j].name),
        a.Holds (Step.State.init r.sv.v) is) →
      ∀ x, inputKind r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x = some K →
      Within r.sv.L r.sv.lf (run r.sv.v (Step.State.init r.sv.v) is).1 → r.sv.L.written.input x = true →
      ((inputVals r.sv.L (r.c.checked r.sv.v r.sv.mem).callerStructureFree x).isSome ∨
        step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x =
          ⟨(run r.sv.v (Step.State.init r.sv.v) is).1, .halted (.notEnabled .unmatched), [], []⟩) →
      (StepFits r.sv.L r.c.P r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x ∨
        ∀ inp, r.Takes K inp → BoundObligation r.sv.L r.c.P r.sv.v (r.c.checked r.sv.v r.sv.mem) r.sv.senv r.sv.coded False inp) →
      ((∀ tr, (embedV (T := T) r.sv.L r.sv.v.event (Ty.up _ r.sv.v.event_isStructureFree tr)).isSome →
        DeadlineFits r.sv.L r.sv.v.deadlines[j] (run r.sv.v (Step.State.init r.sv.v) is).1 x tr) ∨
        ∀ inp, r.Takes K inp → DeadlineBoundUnsat r.sv.L r.c.P (r.c.checked r.sv.v r.sv.mem) r.sv.senv r.sv.coded r.sv.v.deadlines[j] inp) →
      r.sv.v.deadlines[j].Keeps (instFitsAt r.sv.L.count r.sv.v.machines)
        (fun tr => (embedV (T := T) r.sv.L r.sv.v.event (Ty.up _ r.sv.v.event_isStructureFree tr)).isSome)
        (run r.sv.v (Step.State.init r.sv.v) is).1 x := by
  have hq := h
  have hinit := r.sv.initHolds
  intro is has x hk hW hxb hx hfit hrf
  have chk := r.c.checked r.sv.v r.sv.mem
  obtain ⟨hinv, hsupp, hkeys, hheld⟩ :=
    run_state chk (r.c.equivariant r.sv.v r.sv.mem) hinit is (targetAssumes_valid has)
  exact state_keeps chk r.sv.senv (fun inp hm hof => hq inp (Answered.takes_of hk hm hof)) hinv hsupp hheld hkeys hW
    hxb hx (hfit.imp_right fun h inp hm hof => h inp (Answered.takes_of hk hm hof))
    (hrf.imp_right fun h inp hm hof => h inp (Answered.takes_of hk hm hof))

end

/-- An input kind's proof on a fault or deadline target, with the facts its theorem rests on. -/
inductive KindProof (r : Answered T) (K : InputKind) (q : KindQuestion r.sv.v) where
  | proved (backed : r.Trusted → r.KindBacked K q .proved)
  | withinBounds (backed : r.Trusted → r.KindBacked K q .withinBounds)

section
variable {c : CheckedSpec T} {sv : CheckedService c} {o : Only}

def KindRead.about? (kr : KindRead sv o) (g : FaultTarget) :
    ((q : Question sv.L sv.v sv.lf sv.senv.nT) × kr.Cell o q) → Option (QuestionAnswer (LineOf.Cex T))
  | ⟨⟨_, some g', _, _⟩, a⟩ => if g' = g then Kept.get? a else none
  | ⟨⟨_, none, _, _⟩, _⟩ => none

theorem KindRead.status_about (kr : KindRead sv o) {g : FaultTarget} :
    ∀ {p : (q : Question sv.L sv.v sv.lf sv.senv.nT) × kr.Cell o q}, p.1.target = some g →
      Kept.status p.2 = QuestionAnswer.status? (kr.about? g p)
  | ⟨⟨_, some g', _, _⟩, a⟩, h => by
    cases h
    simp only [KindRead.about?, Kept.status, ite_true]

end

/-- The first answer with a model, with the step and what the model shows. -/
def firstModel {α : Type} (as : List (InputStep × QuestionAnswer α)) : Option (InputStep × α) :=
  as.findSome? fun | (step, .model shown) => some (step, shown) | _ => none

/-- The first answer with no answer, with the step. -/
def firstUndecided {α : Type} (as : List (InputStep × QuestionAnswer α)) : Option (InputStep × LineOf.Undecided) :=
  as.findSome? fun | (step, .undecided u) => some (step, u) | _ => none

theorem unsat_of_none {α : Type} {as : List (InputStep × QuestionAnswer α)} (hm : firstModel as = none)
    (hu : firstUndecided as = none) : ∀ a ∈ as, a.2 = .unsat := by
  intro ⟨step, a⟩ h
  have h1 := List.findSome?_eq_none_iff.1 hm _ h
  have h2 := List.findSome?_eq_none_iff.1 hu _ h
  cases a <;> simp_all

theorem firstUndecided_of {α : Type} {as : List (InputStep × QuestionAnswer α)} {step : InputStep}
    {u : LineOf.Undecided} (h : (step, .undecided u) ∈ as) : (firstUndecided as).isSome := by
  cases e : firstUndecided as with
  | some _ => rfl
  | none => simpa using List.findSome?_eq_none_iff.1 e _ h

theorem firstModel_some {α : Type} {as : List (InputStep × QuestionAnswer α)} {step : InputStep} {x : α}
    (h : (step, .model x) ∈ as) : ∃ y, firstModel as = some y := by
  cases e : firstModel as with
  | some y => exact ⟨y, rfl⟩
  | none => simpa using List.findSome?_eq_none_iff.1 e _ h

namespace Answered
variable (r : Answered T)

/-- The answers to the fault target's questions at the steps that take inputs of the kind `K`, in the steps' order. -/
def faultAnswers (K : InputKind) (g : FaultTarget) : List (InputStep × QuestionAnswer (LineOf.Cex T)) :=
  r.read.kinds.flatMap fun kr =>
    if kr.kind = K.unsplit then (kr.cells.filterMap (kr.about? g)).map (kr.step, ·) else []

def deadlineAnswers (K : InputKind) (j : Fin r.sv.v.deadlines.length) :
    List (InputStep × (QuestionAnswer Unit × QuestionAnswer (DeadlineShown T))) :=
  (r.read.deadline j).1.asks.flatMap fun rr =>
    if rr.kind = K.unsplit then (Kept.get? rr.cell).toList.map (rr.step, ·) else []

/-- The answers to the deadline's target questions at the steps that take inputs of the kind `K`. -/
def deadlineTargets (K : InputKind) (j : Fin r.sv.v.deadlines.length) : List (InputStep × QuestionAnswer (DeadlineShown T)) :=
  (r.deadlineAnswers K j).map fun x => (x.1, x.2.2)

variable {r}

theorem mem_faultAnswers {K : InputKind} {g : FaultTarget} {kr : KindRead r.sv r.o} (hkr : kr ∈ r.read.kinds)
    (he : kr.inp.unsplitKind = K.unsplit) {p} (hp : p ∈ kr.cells) {a : QuestionAnswer (LineOf.Cex T)}
    (ha : kr.about? g p = some a) : (kr.step, a) ∈ r.faultAnswers K g :=
  List.mem_flatMap.2 ⟨kr, hkr, by simp only [kr.kind_eq, he, ↓reduceIte]; exact List.mem_map.2 ⟨a, List.mem_filterMap.2 ⟨p, hp, ha⟩, rfl⟩⟩

theorem mem_deadlineAnswers {K : InputKind} {j : Fin r.sv.v.deadlines.length} {rr : DeadlineRead r.sv r.o (r.read.deadline j).1.deadline}
    (hrr : rr ∈ (r.read.deadline j).1.asks) (he : rr.inp.unsplitKind = K.unsplit) {x}
    (hx : Kept.get? rr.cell = some x) : (rr.step, x) ∈ r.deadlineAnswers K j :=
  List.mem_flatMap.2 ⟨rr, hrr, by simp only [rr.kind_eq, he, ↓reduceIte, hx]; exact List.mem_singleton_self _⟩

theorem takes_asked {K : InputKind} {inp : SymInput r.sv.L r.sv.v r.sv.lf r.sv.senv.nT}
    (h : r.Takes K inp) : ∃ kr ∈ r.read.kinds, kr.inp = inp := by
  have := h.1
  rw [Answered.Kinds, ← r.read.inputs] at this
  exact List.mem_map.1 this

theorem targetUnsat_of {K : InputKind} {g : FaultTarget}
    (hk : r.o.keeps (.fault g) = true) (hu : ∀ a ∈ r.faultAnswers K g, a.2 = .unsat) {kr : KindRead r.sv r.o}
    (hkr : kr ∈ r.read.kinds) (he : kr.inp.unsplitKind = K.unsplit) : kr.targetUnsat g = true := by
  refine List.all_eq_true.2 fun p hp => ?_
  by_cases hg : p.1.target = some g
  · have hkept : kr.kept r.o p.1 = true := by
      simp only [KindAsked.kept, hg]; exact Bool.or_eq_true_iff.2 (.inr hk)
    have hs := kr.status_about hg
    cases ha : kr.about? g p with
    | none =>
      rw [ha] at hs
      exact absurd (Kept.status_skipped hs) (by simp [hkept])
    | some a =>
      have := hu (kr.step, a) (mem_faultAnswers hkr he hp ha)
      simp only at this
      simp [hs, ha, this, QuestionAnswer.status?, QuestionAnswer.status]
  · simp [hg]

end Answered

/-- The kind's proof on the fault target, where `--only` keeps it and each question about the target at each step that
takes inputs of the kind is unsat: proved where every step stays within the bounds, else within the bounds. -/
def faultProof (r : Answered T) (K : InputKind) (g : FaultTarget)
    (hk : r.o.keeps (.fault g) = true) (hu : ∀ a ∈ r.faultAnswers K g, a.2 = .unsat) : KindProof r K (.fault g) :=
  have unsat {inp} (h : r.Takes K inp) : ∃ kr ∈ r.read.kinds, kr.inp = inp ∧ kr.targetUnsat g = true :=
    let ⟨kr, hkr, e⟩ := Answered.takes_asked h
    ⟨kr, hkr, e, Answered.targetUnsat_of hk hu hkr (e ▸ h.2)⟩
  if hb : r.read.boundsUnsat = true ∧ r.fits = true then
    .proved fun t => ⟨r.sv.fits_eq ▸ hb.2, r.read.boundObligations t hb.1 False, fun _ h =>
      let ⟨kr, hkr, e, hu⟩ := unsat h
      e ▸ KindRead.faultObligation (t.1 kr hkr) hu fun _ _ _ => r.read.boundObligations t hb.1 False kr.inp (e ▸ h.1)⟩
  else .withinBounds fun t _ hF _ h =>
    let ⟨kr, hkr, e, hu⟩ := unsat h
    e ▸ KindRead.faultObligation (t.1 kr hkr) hu fun _ _ _ => .inr hF

/-- Whether some kind's step, tracking the deadline's waiting trigger, may go past the bounds, or a question about
the deadline has no answer. -/
def DeadlineKindsRead.left {c : CheckedSpec T} {sv : CheckedService c} {o : Only} (rk : DeadlineKindsRead sv o) : Bool :=
  rk.asks.any fun rr => let st := rr.status; st.bound == .sat || st.bound == .undecided || st.target == .undecided

theorem DeadlineRead.status_of {c : CheckedSpec T} {sv : CheckedService c} {o : Only} {deadline : DeadlineV T Nat sv.v.data sv.v.event}
    {rr : DeadlineRead sv o deadline} {b : QuestionAnswer Unit} {t : QuestionAnswer (DeadlineShown T)} (h : Kept.get? rr.cell = some (b, t)) :
    rr.status = ⟨b.status, t.status⟩ := by
  simp [DeadlineRead.status, h]

/-- The kind's proof on the deadline, where `--only` keeps it and its target question at each step that takes inputs
of the kind is unsat: proved where every step stays within the bounds and so does each of these steps tracking the
trigger, else within them. -/
def deadlineProof (r : Answered T) (K : InputKind) (j : Fin r.sv.v.deadlines.length)
    (hk : r.o.keeps (.deadline r.sv.v.deadlines[j].name) = true) (hu : ∀ a ∈ r.deadlineAnswers K j, a.2.2 = .unsat) :
    KindProof r K (.deadline j) :=
  let rk := (r.read.deadline j).1
  have hrk : rk ∈ r.read.deadlines := (r.read.deadline j).2.1
  have hr : rk.deadline = r.sv.v.deadlines[j] := (r.read.deadline j).2.2
  have asked {inp} (h : r.Takes K inp) : ∃ rr ∈ rk.asks, rr.inp = inp ∧ rr.inp.unsplitKind = K.unsplit := by
    have := h.1
    rw [Answered.Kinds, ← rk.inputs] at this
    obtain ⟨rr, hrr, e⟩ := List.mem_map.1 this
    exact ⟨rr, hrr, e, e ▸ h.2⟩
  have target {rr} (hrr : rr ∈ rk.asks) (he : rr.inp.unsplitKind = K.unsplit) : rr.status.target = .unsat := by
    have hkept : rr.kept r.o = true := by
      simp only [DeadlineAsked.kept, hr]
      exact hk
    have hx := Kept.get?_of_true hkept rr.cell
    generalize Kept.get hkept rr.cell = x at hx
    obtain ⟨b, t⟩ := x
    have hm := Answered.mem_deadlineAnswers hrr he hx
    rw [DeadlineRead.status_of hx]
    have : t = .unsat := hu _ hm
    simp [this, QuestionAnswer.status]
  if hb : r.read.boundsUnsat = true ∧ r.fits = true ∧ rk.left = false ∧
      rk.asks.all fun rr => rr.kind != K.unsplit || rr.status.bound == .unsat then
    .proved fun t => ⟨r.sv.fits_eq ▸ hb.2.1, r.read.boundObligations t hb.1 False, fun inp h =>
      let ⟨rr, hrr, e, he⟩ := asked h
      have hs := DeadlineRead.reads (t.2.1 rk hrk rr hrr)
      hr ▸ e ▸ ⟨hs.1 (target hrr he), hs.2 (by
        have := List.all_eq_true.1 hb.2.2.2 rr hrr; rw [rr.kind_eq, he] at this; simpa using this)⟩⟩
  else .withinBounds fun t inp h =>
    let ⟨rr, hrr, e, he⟩ := asked h
    hr ▸ e ▸ (DeadlineRead.reads (t.2.1 rk hrk rr hrr)).1 (target hrr he)

/-- What the kind's questions on a fault or deadline target came to: an `open` entry, from its first step whose
question has a model, else its first step whose question has no answer; or, where every question about the target at
its steps is unsat, the kind's proof, which its theorem backs. -/
inductive KindEnd (r : Answered T) (K : InputKind) (q : KindQuestion r.sv.v) where
  | opened (o : (LineOf.Open T))
  | backed (l : KindProof r K q)

def KindEnd.open? {r : Answered T} {K : InputKind} {q : KindQuestion r.sv.v} : KindEnd r K q → Option (LineOf.Open T)
  | .opened o => some o
  | .backed _ => none

/-- The kind's end on a target question, where `--only` keeps the target. -/
def kindEnd (r : Answered T) (K : {K // K ∈ inputKinds r.sv.v}) : (q : KindQuestion r.sv.v) → Option (KindEnd r K.1 q)
  | .bounds | .deadlineBounds _ => none
  | .fault g =>
    if hk : r.o.keeps (.fault g) then
      let as := r.faultAnswers K.1 g
      match hm : firstModel as with
      | some (step, cex) => some (.opened (.notInductive K.1 step cex none none))
      | none => match hd : firstUndecided as with
        | some (step, u) => some (.opened (u.atStep K.1 step))
        | none => some (.backed (faultProof r K.1 g hk (unsat_of_none hm hd)))
    else none
  | .deadline j =>
    if hk : r.o.keeps (.deadline r.sv.v.deadlines[j].name) then
      let as := r.deadlineTargets K.1 j
      match hm : firstModel as with
      | some (step, cex, trigger, bs) => some (.opened (.notInductive K.1 step cex trigger (some bs)))
      | none => match hd : firstUndecided as with
        | some (step, u) => some (.opened (u.atStep K.1 step))
        | none => some (.backed (deadlineProof r K.1 j hk fun a ha =>
          unsat_of_none hm hd (a.1, a.2.2) (List.mem_map.2 ⟨a, ha, rfl⟩)))
    else none

/-- Why prove did not settle the target question: each input kind's `open` entry, in the input kinds' order. -/
def Answered.opens (r : Answered T) (q : KindQuestion r.sv.v) : List (LineOf.Open T) :=
  (inputKinds r.sv.v).attach.filterMap fun K => (kindEnd r K q).bind (·.open?)

/-- Whether prove judges the target by input kinds' proofs. -/
def Target.stepped : Target → Bool
  | .fault _ | .deadline _ => true
  | .behavior _ => false

abbrev Opens := {os : List (LineOf.Open T) // os ≠ []}

/-- prove's verdict on the target `t`: each kind says which targets it can be of, and a verdict a theorem gives
carries what prove read and the facts that theorem rests on, given that the answers it read are Z3's. A verdict within
the bounds says why prove did not show that every step stays within them, and one that leaves the target open says
why. -/
inductive ProveVerdict (T : Ir.TypeTable) (t : Target) where
  | proved (h : t.stepped = true) (r : Answered T) (backed : r.Trusted → r.Proves t)
  | withinBounds (h : t.stepped = true) (r : Answered T) (backed : r.Trusted → r.ProvesWithin t) (gap : BoundsGap)
  | unproved (h : t.stepped = true) (opens : Opens (T := T))
  /-- A question about `t` has no answer, and none about `t` has a model. -/
  | undecided (opens : Opens (T := T))
  | unreachable (h : (t matches .behavior _) = true) (r : Answered T) (backed : r.Trusted → r.ShowsDead t)
  | unreachableWithinBounds (h : (t matches .behavior _) = true) (r : Answered T)
    (backed : r.Trusted → r.ShowsDeadWithin t) (gap : BoundsGap)
  /-- prove did not show the behavior target `t` unreachable. -/
  | notUnreachable (h : (t matches .behavior _) = true)

/-- The stage that judges the target after prove. A target prove judges by input kinds' proofs goes on only with a
verdict that leaves it open (`Target.route_open`). -/
def Target.route : (t : Target) → Option (ProveVerdict T t) → Route
  | _, some (.proved ..) | _, some (.unreachable ..) => .prove
  | _, some (.withinBounds ..) | _, some (.unreachableWithinBounds ..) => .explore
  | t, some (.unproved ..) | t, some (.undecided ..) => searched t
  | _, some (.notUnreachable _) => .search
  | .fault _, none | .deadline _, none => .prove
  | .behavior _, none => .search
where
  /-- Where a target prove leaves open goes on: a run that breaks a fault or reaches a behavior is searched for, and a
  deadline's verdict is explore's. -/
  searched : Target → Route
    | .fault _ | .behavior _ => .search
    | .deadline _ => .explore

/-- Whether prove's verdict leaves the target open: all but a verdict at any depth, within the bounds included, whose
later lines speak within them too. -/
def ProveVerdict.open {t : Target} : ProveVerdict T t → Bool
  | .proved .. | .unreachable .. => false
  | _ => true

theorem Target.route_open {t : Target} {v : Option (ProveVerdict T t)} (hs : t.stepped = true) (h : t.route v ≠ .prove) :
    ∃ p, v = some p ∧ p.open = true := by
  cases t <;> simp [Target.stepped] at hs <;> rcases v with _ | p <;> simp [Target.route] at h ⊢ <;>
    cases p <;> simp_all [ProveVerdict.open]

theorem Target.route_search {t : Target} {v : Option (ProveVerdict T t)} (h : t.route v = .search) :
    ∀ n, t ≠ .deadline n := by
  cases t with
  | fault _ | behavior _ => simp
  | deadline _ =>
    exfalso
    rcases v with _ | p
    · simp [Target.route] at h
    · cases p with
      | notUnreachable hb | unreachable hb _ _ | unreachableWithinBounds hb _ _ _ => cases hb
      | _ => simp [Target.route, Target.route.searched] at h

/-- prove's verdict on `t` with the assumptions its verdict at any depth or within the bounds rests on: a property's
the invariants it took and the timers' firing, an output kind's the runs that fault nowhere. -/
structure ProveEnd (T : Ir.TypeTable) (t : Target) where
  verdict : ProveVerdict T t
  assumes : List Assumed

def ProveEnd.of {t : Target} (firing : List Assumed) (unproved : List Target) (v : ProveVerdict T t) : ProveEnd T t :=
  ⟨v, if t.stepped then targetAssumes firing unproved t else deadAssumes firing⟩

/-- What explore or search gave a target: a run it found, with the fault its last step ends in for a target a fault
breaks; the range it looked in and found none; or, for search, a question with no answer. -/
inductive Later (t : Target) where
  | met (by_ : LineOf.Finder) (trace : String) (steps : Nat) (fault : t.MetFault)
  | looked (l : LineOf.Looked)
  | opened (o : (LineOf.Open T))

def Later.looked? {t : Target} : Later (T := T) t → Option LineOf.Looked
  | .looked l => some l
  | _ => none

def Later.opened? {t : Target} : Later (T := T) t → Option (LineOf.Open T)
  | .opened o => some o
  | _ => none

/-- Where a target is in the stage flow of docs/guarantees.md ("Three stages answer one question per target"): the
stage that ended it or the one that judges it next, with what the stages before gave it. -/
inductive Flow (T : Ir.TypeTable) (t : Target) where
  /-- `--only` leaves the target out, so no stage judges it. -/
  | omitted
  /-- prove's verdict settles the target. -/
  | settled (p : ProveEnd T t) (h : t.route (some p.verdict) = .prove)
  /-- explore judges the target next, as prove's verdict does not settle it. -/
  | toExplore (p : ProveEnd T t) (h : t.route (some p.verdict) ≠ .prove)
  /-- What explore gave ends the target. -/
  | explored (p : ProveEnd T t) (e : Later (T := T) t)
  /-- explore met no run of the target, which search judges next. -/
  | toSearch (p : ProveEnd T t) (h : t.route (some p.verdict) = .search) (e : Later (T := T) t)
  /-- What search gave ends the target. -/
  | searched (p : ProveEnd T t) (e s : Later (T := T) t)

def Flow.prove? {t : Target} : Flow T t → Option (ProveEnd T t)
  | .omitted => none
  | .settled p _ | .toExplore p _ | .explored p _ | .toSearch p .. | .searched p .. => some p

/-- What explore and search gave the target, in their order. -/
def Flow.later {t : Target} : Flow T t → List (Later (T := T) t)
  | .omitted | .settled .. | .toExplore .. => []
  | .explored _ e | .toSearch _ _ e => [e]
  | .searched _ e s => [e, s]

/-- Where prove's verdict on a target `--only` keeps puts it: settled, or on to explore. -/
def Flow.ofEnd {t : Target} (p : ProveEnd T t) : Flow T t :=
  if h : t.route (some p.verdict) = .prove then .settled p h else .toExplore p h

structure JudgedTarget (v : ServiceV T) extends Aimed v where
  flow : Flow T target
  /-- The test input file the target's line names, under examples/generated, with the trace it holds: written as the
  line is printed, so a run that stops before the line leaves no file of it. -/
  testInput : Option (String × TraceFile) := none

structure ServiceTargets (c : CheckedSpec T) where
  sv : CheckedService c
  targets : List (JudgedTarget sv.v)

structure Session where
  /-- The spec's type table. -/
  T : Ir.TypeTable
  cm : CheckedModel T
  name : String
  /-- The root module, which with the IR's text names the spec and so keys the answer cache. -/
  root : String
  /-- The IR the run loaded, whose printed text keys the answer cache (`programKey`). -/
  ir : Trace.Wire
  opts : Options
  solver : Solver
  /-- The last stage the command runs: prove's own, explore's, or search's. -/
  stages : Route

def Session.rm (r : Session) : SessionModel r.T := ⟨r.name, r.cm.model⟩

structure Proven (c : CheckedSpec T) where
  services : List (ServiceTargets c)
  /-- Every target a fault of a service can break is one of its targets. -/
  faults : ∀ sr ∈ services, ∀ g ∈ faultTargetsOf sr.sv.v, ∃ t ∈ sr.targets, t.target = .fault g
  inputs : List String

/-- The part of the answer cache's key that names the program: the IR's printed text, which no two programs share, so
two programs never share a cached answer. -/
def programKey (ir : Trace.Wire) : { s : String // ∀ {j j' : Trace.Wire} {p p' : Surface.Program},
    Surface.readProgram j = .ok p → Surface.readProgram j' = .ok p' → j.print = s → j'.print = s → p = p' } :=
  ⟨ir.print, fun h h' e e' => Surface.readProgram_print_inj h h' (e.trans e'.symm)⟩

theorem faultVerdict_skipped {g : FaultTarget} {fits : Bool} {ks : List KindStatus}
    (h : faultVerdict g fits ks = .skipped) : .skipped ∈ meetingStatuses g ks := by
  unfold faultVerdict at h
  simp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i hs; simpa using hs
  split at h <;> cases h

theorem faultVerdict_undecided {g : FaultTarget} {fits : Bool} {ks : List KindStatus}
    (h : faultVerdict g fits ks = .undecided) : .sat ∉ meetingStatuses g ks ∧ .undecided ∈ meetingStatuses g ks := by
  unfold faultVerdict at h
  simp only at h
  split at h
  · cases h
  split at h
  · rename_i hs hu; exact ⟨by simpa using hs, by simpa using hu⟩
  split at h
  · cases h
  split at h <;> cases h

theorem faultVerdict_unproved {g : FaultTarget} {fits : Bool} {ks : List KindStatus}
    (h : faultVerdict g fits ks = .unproved) : .sat ∈ meetingStatuses g ks := by
  unfold faultVerdict at h
  simp only at h
  split at h
  · rename_i hs; simpa using hs
  split at h
  · cases h
  split at h
  · cases h
  split at h <;> cases h

theorem deadlineVerdict_skipped {rs : List DeadlineStatus} {fits : Bool} {ks : List KindStatus}
    (h : deadlineVerdict rs fits ks = .skipped) : ∃ st ∈ rs, st.target = .skipped := by
  unfold deadlineVerdict at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i hs; simpa using hs
  split at h <;> cases h

theorem deadlineVerdict_undecided {rs : List DeadlineStatus} {fits : Bool} {ks : List KindStatus}
    (h : deadlineVerdict rs fits ks = .undecided) :
    (∀ st ∈ rs, st.target ≠ .sat) ∧ ∃ st ∈ rs, st.target = .undecided := by
  unfold deadlineVerdict at h
  split at h
  · cases h
  split at h
  · rename_i hs hu; exact ⟨by simpa using hs, by simpa using hu⟩
  split at h
  · cases h
  split at h <;> cases h

theorem deadlineVerdict_unproved {rs : List DeadlineStatus} {fits : Bool} {ks : List KindStatus}
    (h : deadlineVerdict rs fits ks = .unproved) : ∃ st ∈ rs, st.target = .sat := by
  unfold deadlineVerdict at h
  split at h
  · rename_i hs; simpa using hs
  split at h
  · cases h
  split at h
  · cases h
  split at h <;> cases h

namespace Answered
variable (r : Answered T)

/-- What the fault target's questions at every step came to together. -/
abbrev faultStatus (g : FaultTarget) : FaultVerdict := faultVerdict g r.fits (r.read.statuses.map (·.2))

/-- What the deadline's questions at every step came to together. -/
abbrev deadlineStatus (j : Fin r.sv.v.deadlines.length) : DeadlineVerdict :=
  deadlineVerdict (((r.read.deadline j).1.asks.map fun rr => (rr.inp, rr.status)).map (·.2)) r.fits
    (r.read.statuses.map (·.2))

/-- Why prove did not show that every step stays within the bounds: an input type past them or a step the solver
found past them, else a bound question with no answer. -/
def gap : BoundsGap :=
  if !r.fits || r.read.statuses.any (·.2.bound == .sat) then .pastBounds else .noAnswer

/-- Why prove did not show that every step, tracking the deadline's waiting trigger, stays within the bounds. -/
def deadlineGap (j : Fin r.sv.v.deadlines.length) : BoundsGap :=
  if r.gap == .pastBounds || (r.read.deadline j).1.asks.any (·.status.bound == .sat) then .pastBounds else .noAnswer

variable {r}

theorem of_meeting {g : FaultTarget} {st : Status} (h : st ∈ meetingStatuses g (r.read.statuses.map (·.2))) :
    ∃ kr ∈ r.read.kinds, ∃ p ∈ kr.cells, p.1.target = some g ∧ Kept.status p.2 = st := by
  obtain ⟨k, hk, h⟩ := List.mem_flatMap.1 h
  simp only [ServiceRead.statuses, List.map_map, List.mem_map, Function.comp_def] at hk
  obtain ⟨kr, hkr, rfl⟩ := hk
  obtain ⟨⟨g', st'⟩, hm, rfl⟩ := List.mem_map.1 h
  obtain ⟨hab, hg⟩ := List.mem_filter.1 hm
  obtain ⟨p, hp, he⟩ := List.mem_filterMap.1 hab
  cases ht : p.1.target with
  | none => simp [ht] at he
  | some g'' =>
    simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [beq_iff_eq] at hg
    exact ⟨kr, hkr, p, hp, by rw [ht, hg], rfl⟩

theorem faultStatus_ne_skipped {g : FaultTarget} (hw : r.o.keeps (.fault g) = true) :
    r.faultStatus g ≠ .skipped := fun h => by
  obtain ⟨kr, hkr, p, hp, hg, hs⟩ := of_meeting (faultVerdict_skipped h)
  have := Kept.status_skipped hs
  simp only [KindAsked.kept, hg, hw, Bool.or_true] at this
  cases this

theorem opens_ne_nil_of {q : KindQuestion r.sv.v} {K : InputKind} (hK : K ∈ inputKinds r.sv.v) {e : (LineOf.Open T)}
    (h : kindEnd r ⟨K, hK⟩ q = some (.opened e)) : r.opens q ≠ [] :=
  List.ne_nil_of_mem (a := e) (List.mem_filterMap.2 ⟨⟨K, hK⟩, List.mem_attach _ _, by rw [h]; rfl⟩)

theorem fault_opened {K : InputKind} (hK : K ∈ inputKinds r.sv.v) {g : FaultTarget} (hk : r.o.keeps (.fault g) = true)
    (h : (firstModel (r.faultAnswers K g)).isSome ∨ (firstUndecided (r.faultAnswers K g)).isSome) :
    r.opens (.fault g) ≠ [] := by
  have : ∃ e, kindEnd r ⟨K, hK⟩ (.fault g) = some (.opened e) := by
    unfold kindEnd
    simp only [hk, dite_true]
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · simp_all
  obtain ⟨e, he⟩ := this
  exact opens_ne_nil_of hK he

theorem fault_opens_of {g : FaultTarget} {st : Status} (hst : st = .sat ∨ st = .undecided)
    (h : st ∈ meetingStatuses g (r.read.statuses.map (·.2))) (hw : r.o.keeps (.fault g) = true) :
    r.opens (.fault g) ≠ [] := by
  obtain ⟨kr, hkr, p, hp, hg, hs⟩ := of_meeting h
  obtain ⟨K, hK⟩ := stepKinds_listed kr.mem
  obtain ⟨hKl, he⟩ := mem_stepKinds.1 hK
  have hab := kr.status_about hg
  rw [hs] at hab
  obtain ⟨a, ha, hau⟩ : ∃ a, kr.about? g p = some a ∧ a.status = st := by
    cases e : kr.about? g p with
    | none => rw [e] at hab; rcases hst with rfl | rfl <;> simp [QuestionAnswer.status?] at hab
    | some a => rw [e] at hab; exact ⟨a, rfl, hab.symm⟩
  have hmem := mem_faultAnswers hkr he hp ha
  refine fault_opened hKl hw ?_
  cases a with
  | model x => exact .inl (by obtain ⟨y, hy⟩ := firstModel_some hmem; simp [hy])
  | undecided u => exact .inr (firstUndecided_of hmem)
  | unsat => rcases hst with rfl | rfl <;> simp [QuestionAnswer.status] at hau

theorem deadline_opened {K : InputKind} (hK : K ∈ inputKinds r.sv.v) {j : Fin r.sv.v.deadlines.length}
    (hk : r.o.keeps (.deadline r.sv.v.deadlines[j].name) = true)
    (h : (firstModel (r.deadlineTargets K j)).isSome ∨ (firstUndecided (r.deadlineTargets K j)).isSome) :
    r.opens (.deadline j) ≠ [] := by
  have : ∃ e, kindEnd r ⟨K, hK⟩ (.deadline j) = some (.opened e) := by
    unfold kindEnd
    simp only [hk, dite_true]
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · simp_all
  obtain ⟨e, he⟩ := this
  exact opens_ne_nil_of hK he

theorem deadlineRead_mem {j : Fin r.sv.v.deadlines.length} {rr : DeadlineRead r.sv r.o (r.read.deadline j).1.deadline}
    (hrr : rr ∈ (r.read.deadline j).1.asks) : rr.inp ∈ proveInputs r.sv.v r.sv.lf r.sv.senv.nT (stateWidth r.sv.v) := by
  rw [← (r.read.deadline j).1.inputs]; exact List.mem_map.2 ⟨rr, hrr, rfl⟩

theorem deadlineKept {j : Fin r.sv.v.deadlines.length} (hw : r.o.keeps (.deadline r.sv.v.deadlines[j].name) = true)
    (rr : DeadlineRead r.sv r.o (r.read.deadline j).1.deadline) : rr.kept r.o = true := by
  simp only [DeadlineAsked.kept, (r.read.deadline j).2.2]
  exact hw

theorem deadlineStatus_ne_skipped {j : Fin r.sv.v.deadlines.length}
    (hw : r.o.keeps (.deadline r.sv.v.deadlines[j].name) = true) : r.deadlineStatus j ≠ .skipped := fun h => by
  obtain ⟨st, hst, hs⟩ := deadlineVerdict_skipped h
  simp only [List.map_map, List.mem_map, Function.comp_def] at hst
  obtain ⟨rr, hrr, rfl⟩ := hst
  have hx := Kept.get?_of_true (deadlineKept hw rr) rr.cell
  generalize Kept.get (deadlineKept hw rr) rr.cell = x at hx
  obtain ⟨b, t⟩ := x
  rw [DeadlineRead.status_of hx] at hs
  cases t <;> simp [QuestionAnswer.status] at hs

theorem deadline_opens_of {j : Fin r.sv.v.deadlines.length} {st : DeadlineStatus} (hst : st.target = .sat ∨ st.target = .undecided)
    (h : st ∈ (((r.read.deadline j).1.asks.map fun rr => (rr.inp, rr.status)).map (·.2)))
    (hw : r.o.keeps (.deadline r.sv.v.deadlines[j].name) = true) : r.opens (.deadline j) ≠ [] := by
  simp only [List.map_map, List.mem_map, Function.comp_def] at h
  obtain ⟨rr, hrr, rfl⟩ := h
  have hx := Kept.get?_of_true (deadlineKept hw rr) rr.cell
  generalize Kept.get (deadlineKept hw rr) rr.cell = x at hx
  obtain ⟨b, t⟩ := x
  rw [DeadlineRead.status_of hx] at hst
  obtain ⟨K, hK⟩ := stepKinds_listed (deadlineRead_mem hrr)
  obtain ⟨hKl, he⟩ := mem_stepKinds.1 hK
  have hmem : (rr.step, t) ∈ r.deadlineTargets K j := List.mem_map.2 ⟨_, mem_deadlineAnswers hrr he hx, rfl⟩
  refine deadline_opened hKl hw ?_
  cases t with
  | model x => exact .inl (by obtain ⟨y, hy⟩ := firstModel_some hmem; simp [hy])
  | undecided u => exact .inr (firstUndecided_of hmem)
  | unsat => simp [QuestionAnswer.status] at hst

/-- prove's verdict on a fault target `--only` keeps. -/
def faultEnd (g : FaultTarget) (hw : r.o.keeps (.fault g) = true) : ProveVerdict T (.fault g) :=
  match h : r.faultStatus g with
  | .proved => .proved rfl r fun t => ⟨_, r.read.read t, h⟩
  | .withinBounds => .withinBounds rfl r (fun t => ⟨_, _, r.read.read t, h⟩) r.gap
  | .unproved => .unproved rfl ⟨r.opens (.fault g), fault_opens_of (.inl rfl) (faultVerdict_unproved h) hw⟩
  | .undecided => .undecided ⟨r.opens (.fault g), fault_opens_of (.inr rfl) (faultVerdict_undecided h).2 hw⟩
  | .skipped => absurd h (faultStatus_ne_skipped hw)

/-- prove's verdict on a deadline `--only` keeps. -/
def deadlineEnd (j : Fin r.sv.v.deadlines.length) (hw : r.o.keeps (.deadline r.sv.v.deadlines[j].name) = true) :
    ProveVerdict T (.deadline r.sv.v.deadlines[j].name) :=
  match h : r.deadlineStatus j with
  | .proved => .proved rfl r fun t =>
    ⟨_, by rw [(r.read.deadline j).2.2]; exact List.getElem_mem _, by rw [(r.read.deadline j).2.2], _, _,
      r.read.read t, DeadlineKindsRead.read t (r.read.deadline j).2.1, h⟩
  | .withinBounds => .withinBounds rfl r (fun t =>
    ⟨_, by rw [(r.read.deadline j).2.2]; exact List.getElem_mem _, by rw [(r.read.deadline j).2.2], _, _, _,
      r.read.read t, DeadlineKindsRead.read t (r.read.deadline j).2.1, h⟩) (r.deadlineGap j)
  | .unproved => .unproved rfl ⟨r.opens (.deadline j), by
    obtain ⟨_, hm, hs⟩ := deadlineVerdict_unproved h
    exact deadline_opens_of (.inl hs) hm hw⟩
  | .undecided => .undecided ⟨r.opens (.deadline j), by
    obtain ⟨_, _, hm, hs⟩ := deadlineVerdict_undecided h
    exact deadline_opens_of (.inr hs) hm hw⟩
  | .skipped => absurd h (deadlineStatus_ne_skipped hw)

end Answered

section
variable {c : CheckedSpec T} {sv : CheckedService c} (sc : ServiceItems c sv)

/-- The targets prove does not show to hold, proved or within the bounds, from the answers it read. -/
def ServiceItems.unproved (sr : ServiceRead sv sc.o) : List Target :=
  let holds : Other sv.v → Bool
    | .fault g =>
      let st := (Answered.mk sv sc.o sr).faultStatus g
      st == .proved || st == .withinBounds
    | .deadline j =>
      let st := (Answered.mk sv sc.o sr).deadlineStatus j
      st == .proved || st == .withinBounds
  sc.asked.behaviors.map (.behavior ·.target) ++ (sc.others.filter (!holds ·)).map (·.aimed.target)

/-- A fault or deadline target with prove's verdict on it, where `--only` keeps it. -/
def ServiceItems.otherRun (sr : ServiceRead sv sc.o) (unproved : List Target) : Other sv.v → JudgedTarget sv.v
  | .fault g =>
    { toAimed := ⟨.fault g, ()⟩,
      flow := if hw : sc.o.keeps (.fault g) then
        Flow.ofEnd (T := T) <| ProveEnd.of sc.firing unproved <| (Answered.mk sv sc.o sr).faultEnd g hw
      else .omitted }
  | .deadline j =>
    { toAimed := .ofDeadline j,
      flow := if hw : sc.o.keeps (.deadline sv.v.deadlines[j].name) then
        Flow.ofEnd (T := T) <| ProveEnd.of sc.firing unproved <| (Answered.mk sv sc.o sr).deadlineEnd j hw
      else .omitted }

/-- Each behavior target's verdict: one prove asked nothing about is not shown unreachable; of one it asked about,
none of its dead questions has a model where one has no answer, which leaves it undecided, or where every one is
unsat, which shows it unreachable, and within the bounds unless every bound question is unsat too. -/
def ServiceItems.deadRuns (sr : ServiceRead sv sc.o) (unproved : List Target) : List (JudgedTarget sv.v) :=
  let v := sv.v
  let o := sc.o
  let deadOf : (d : BehaviorRead sv) → d ∈ sr.behaviors → ProveVerdict T (.behavior d.ask.target)
    | ⟨.unasked _, ()⟩, _ => .notUnreachable rfl
    | ⟨.asked sh, a⟩, hmem =>
      let r : Answered T := ⟨sv, o, sr⟩
      match a, hmem with
      | .model _, _ => .notUnreachable rfl
      | .undecided u, _ => .undecided ⟨[u.whole .prove], by simp⟩
      | .unsat, hmem =>
        if hb : sr.boundsUnsat = true ∧ r.fits = true then
          .unreachable rfl r fun t => ⟨sh.gs, sh.j, sh.hj, rfl, sh.byQuery, r.sv.fits_eq ▸ hb.2,
            sh.showsObligation (t.2.2 _ hmem) rfl (sr.boundObligations t hb.1 False)⟩
        else
          .unreachableWithinBounds rfl r (fun t => ⟨sh.gs, sh.j, sh.hj, rfl, sh.byQuery,
            fun _ hF => sh.showsObligation (t.2.2 _ hmem) rfl (fun _ _ => .inr hF)⟩) r.gap
  sr.behaviors.attach.map fun ⟨d, hd⟩ =>
    { toAimed := ⟨.behavior d.ask.target, ()⟩,
      flow := if o.keeps (.behavior d.ask.target) then
        Flow.ofEnd (ProveEnd.of sc.firing unproved (deadOf d hd)) else .omitted }

end

structure ServiceJudged (c : CheckedSpec T) where
  run : ServiceTargets c
  /-- Every target a fault of the service can break is one of its targets. -/
  faults : ∀ g ∈ faultTargetsOf run.sv.v, ∃ t ∈ run.targets, t.target = .fault g

/-- What one service's questions came to: its targets' verdicts, read off the answers each question holds. -/
def judgeService {c : CheckedSpec T} (sv : CheckedService c) (sc : ServiceItems c sv) (sr : ServiceRead sv sc.o) :
    ServiceJudged c :=
  let unproved := sc.unproved sr
  { run := ⟨sv, sc.deadRuns sr unproved ++ sc.others.map (sc.otherRun sr unproved)⟩,
    faults := fun g hg => ⟨_, List.mem_append_right _ (List.mem_map_of_mem (sc.faults g hg)), rfl⟩ }

/-- Where a prove or search question stands in the run: by its service's place, then its step's, question's,
deadline's or target's. A question's direct cache key reads its place, so no two questions share one
(`QName.words_inj`). -/
inductive QName where
  | kind (service step question : Nat)
  | deadline (service deadline step : Nat) (target : Bool)
  | shows (service behavior step : Nat)
  /-- search's question whether the step breaks the fault target, by the target's place among the service's. -/
  | brk (service target step : Nat)
  /-- search's question whether the step breaks any fault target. -/
  | breaks (service step : Nat)

def QName.words : QName → List String
  | .kind s k i => ["kind", toString s, toString k, toString i]
  | .deadline s j k t => [if t then "deadline" else "bound", toString s, toString j, toString k]
  | .shows s b k => ["shows", toString s, toString b, toString k]
  | .brk s t k => ["break", toString s, toString t, toString k]
  | .breaks s k => ["breaks", toString s, toString k]

theorem QName.words_inj {a b : QName} (h : a.words = b.words) : a = b := by
  have hn (m n : Nat) : toString m = toString n ↔ m = n := Nat.repr_inj
  rcases a with ⟨_, _, _⟩ | ⟨_, _, _, _ | _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;>
    rcases b with ⟨_, _, _⟩ | ⟨_, _, _, _ | _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> simp_all [QName.words]

def askOne {α : Type} (inputs : List String) (name : QName) (script : Prefixed)
    (read : Smt.Answer → Except String α) : Asks (Except String α) :=
  read <$> Asks.one [(directKey inputs name.words, Thunk.pure (some script))]

/-- The service's questions, at its place, and what their answers make together. Each step's questions about targets
are sent after one prefix, its `StepAsk.sharedPrefix` (`questions_sent`); every other question after its own. -/
def readService (inputs header : List String) {c : CheckedSpec T} (sv : CheckedService c)
    (sc : ServiceItems c sv) :
    Asks (Except String (ServiceRead sv sc.o)) :=
  let si := sv.place
  let o := sc.o
  let sa := sc.asked
  let chk := c.checked sv.v sv.mem
  let cell (ka : KindAsked sv) (targets : Prefixed) (i : Nat) (q : Question sv.L sv.v sv.lf sv.senv.nT) :
      Asks (Except String {p : (q' : Question sv.L sv.v sv.lf sv.senv.nT) × ka.Cell o q' // p.1 = id q}) :=
    if hk : ka.kept o q then
      if solverAsks q then
        let sent : Prefixed := if q.target.isSome then targets else q.ask.prefixed header
        (fun e => e.map fun a => ⟨⟨q, Kept.of hk a⟩, rfl⟩) <$> askOne inputs (.kind si ka.index i) sent
          (stepAnswer c sv.v chk sv.L sv.senv sv.callerStructureFree ka.step q)
      else pure (.ok ⟨⟨q, Kept.of hk .unsat⟩, rfl⟩)
    else pure (.ok ⟨⟨q, Kept.skip (by simpa using hk)⟩, rfl⟩)
  let kinds := Asks.each (fun (kr : KindRead sv o) => kr.toKindAsked) id (fun _ ka =>
    let targets := ka.ask.1.sharedPrefix header ka.qs.1.2.length
    let placed := ka.qs.1.2.mapFinIdx fun j q h => (q, (⟨targets, ⟨j, h⟩⟩ : Prefixed))
    (fun e => e.map fun ⟨cs, h⟩ =>
        ⟨{ toKindAsked := ka, cells := cs, aligned := by simpa [placed, map_mapFinIdx_fst] using h }, rfl⟩) <$>
      Asks.each (fun (p : (q' : Question sv.L sv.v sv.lf sv.senv.nT) × ka.Cell o q') => p.1) Prod.fst
        (fun i ⟨q, sent⟩ => cell ka sent i q) placed) sa.kinds
  let deadlines := Asks.each (fun (rk : DeadlineKindsRead sv o) => rk.deadline) (fun (rk : DeadlineKinds sv) => rk.deadline) (fun j rk =>
    let asks := Asks.each (fun (rr : DeadlineRead sv o rk.deadline) => rr.inp) (fun (ra : DeadlineAsked rk.deadline) => ra.inp)
      (fun _ ra =>
      if hk : ra.kept o then
        let b := askOne inputs (.deadline si j ra.index false) (ra.qs.1.1.prefixed header)
          (questionAnswerOf fun _ => .ok (.model ()))
        let t := askOne inputs (.deadline si j ra.index true) (ra.qs.1.2.prefixed header)
          (deadlineAnswer c sv.v chk sv.L sv.senv sv.callerStructureFree rk.deadline ra.step ra.inp)
        (fun b t => do pure ⟨{ toDeadlineAsked := ra, cell := Kept.of hk (← b, ← t) }, rfl⟩) <$> b <*> t
      else pure (.ok ⟨{ toDeadlineAsked := ra, cell := Kept.skip (by simpa using hk) }, rfl⟩)) rk.asks
    (fun e => e.map fun ⟨as, h⟩ => ⟨{ deadline := rk.deadline, asks := as, inputs := h.trans rk.inputs }, rfl⟩) <$>
      asks) sa.deadlines
  let behaviors := Asks.each (fun (br : BehaviorRead sv) => br.ask) id (fun b ba => match ba with
    | .unasked g => pure (.ok ⟨⟨.unasked g, ()⟩, rfl⟩)
    | .asked sh =>
      let asks := sh.asks.zipIdx.filterMap fun (p, k) => p.shows.1.map fun q =>
        (directKey inputs (QName.shows si b k).words, Thunk.mk fun _ => some (q.prefixed header))
      (fun e => e.map fun a => ⟨⟨.asked sh, a⟩, rfl⟩) <$> (questionAnswerOf fun _ => .ok (.model ())) <$>
        Asks.one asks) sa.behaviors
  (fun ks rs bs => do
    let ⟨ks, hk⟩ ← ks
    let ⟨rs, hr⟩ ← rs
    let ⟨bs, _⟩ ← bs
    let sr : ServiceRead sv o :=
      { kinds := ks, deadlines := rs, behaviors := bs,
        inputs := by rw [← sa.inputs, ← List.map_id sa.kinds, ← hk, List.map_map]; rfl,
        deadlines_deadline := by rw [← sa.deadlines_deadline, hr] }
    pure sr) <$> kinds <*> deadlines <*> behaviors

def proveStage (r : Session) : CliM (Option (Proven r.cm.checked)) := do
  let cm := r.cm
  let opts := r.opts
  let solver := r.solver
  let c := cm.checked
  let engine ← IO.asTask (prio := .dedicated) do return Sha256.hex (← IO.FS.readBinFile (← IO.appPath))
  let all : List ((sv : CheckedService c) × ServiceItems c sv) :=
    cm.services.map fun sv => ⟨sv, serviceItems c sv (opts.keeping sv.v)⟩
  let judged (s : ServiceV r.T) (t : Target) : Bool := opts.keeps s t
  let scopes := all.filter fun ⟨sv, sc⟩ => opts.only.isNone || sc.targets.any (judged sv.v ·.target)
  if let some kept := opts.only then
    if !all.any fun ⟨sv, sc⟩ => sc.targets.any (judged sv.v ·.target) then
      let names := all.flatMap fun ⟨sv, sc⟩ =>
        sc.targets.map fun t => targetId sv.v t.target
      let such := match names with
        | n :: _ => s!", such as {n}"
        | [] => ""
      emit (LineOf.usageArguments s!"--only {kept} keeps no target, so the run would judge \
        nothing: a key reads as <service>/<target>, as a line's `id` prints it{such}")
      return none
  let inputs := [← IO.ofExcept (← IO.wait engine), Sha256.hex (programKey r.ir).1.toUTF8, r.root, r.name]
  -- Each service's questions, each keeping its answer in the place of its question, keyed by that place.
  let mut asked : Asks (Array ((s : (sv : CheckedService c) × ServiceItems c sv) ×
    Except String (ServiceRead s.1 s.2.o))) := pure #[]
  for ⟨sv, sc⟩ in scopes do
    asked := (fun xs rd => xs.push ⟨⟨sv, sc⟩, rd⟩) <$> asked <*> readService inputs solver.header sv sc
  let some results ← asked.run solver opts.jobs | return none
  let mut read : Array ((s : (sv : CheckedService c) × ServiceItems c sv) × ServiceRead s.1 s.2.o) := #[]
  for ⟨scope, rd⟩ in results do
    match rd with
    | .ok rd => read := read.push ⟨scope, rd⟩
    | .error m => return ← stop m
  let judged := read.toList.map fun ⟨⟨sv, sc⟩, rd⟩ => judgeService sv sc rd
  return some
    { services := judged.map (·.run)
      inputs := inputs
      faults := fun sr hsr => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hsr; exact j.faults }

end Tazuna.Cli
