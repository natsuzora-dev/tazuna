import Tazuna.Cli.Model
import Tazuna.Trace.Run
import Tazuna.Smt.Prove
import Tazuna.Semantics.After
import Tazuna.Smt.ServiceLayout
import Tazuna.Smt.Dead
import Tazuna.Smt.RespStepThm
import Tazuna.Ir.Content
import Tazuna.Ir.SurfaceThm
import Tazuna.Smt.FaultVerdict
import Tazuna.Smt.ResponseVerdict
import Tazuna.Semantics.FaultCover
import Tazuna.Cli.ProveRead

namespace Tazuna.Cli

open Lean (Json)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

abbrev Show := StateM Bind

-- A report shows a value without a wire form (an outside id whose name another id has) as null.
set_option linter.tazuna.silentDefault false in
def wireOf (t : Ty) (x : t.den0) : Show Wire := do
  let ns := (← get).bind (idsOf t x)
  set ns
  pure ((Trace.enc ns.idName t x).getD .null)

def stateWire {v : ServiceV} (s : State v) : Show Wire := do
  let records ← wireOf v.records s.records
  let machines ← s.machines.toSigma.mapM fun ⟨m, insts⟩ => do
    let is ← insts.1.mapM fun i => do
      pure (Wire.obj [("key", ← wireOf m.key i.key), ("state", ← wireOf m.state i.state)])
    pure (m.name, Wire.arr is)
  let pending ← s.pending.mapM fun p => do
    pure (Wire.obj [("id", .num p.id), ("external", .str p.external), ("name", .str p.request.name),
      ("input", ← wireOf p.request.input p.request.value)])
  pure (.obj [("records", records), ("machines", .obj machines), ("pending", .arr pending), ("now", .num s.now),
    ("fresh", .num s.fresh), ("nextId", .num s.nextId)])

def inputWire {v : ServiceV} : Input v → Show Wire
  | .command i caller input => do
    let x := v.commands.get i
    pure (.obj [("command", .str x.name), ("caller", ← wireOf v.caller caller), ("input", ← wireOf x.input input)])
  | .query i caller input => do
    let q := v.queries.get i
    pure (.obj [("query", .str q.name), ("caller", ← wireOf v.caller caller), ("input", ← wireOf q.input input)])
  | .answer to ⟨t, value⟩ => do pure (.obj [("answer", .num to), ("value", ← wireOf t value)])
  | .event i value => do
    let x := v.subscriptions.get i
    pure (.obj [("event", .str x.name), ("value", ← wireOf x.event value)])
  | .clock time none => pure (.obj [("clock", .num time)])
  | .clock time (some t) => do
    let m := v.machines.get t.machine
    pure (.obj [("clock", .num time), ("machine", .str m.name), ("key", ← wireOf m.key t.key)])

/-- A question about one input kind's step: about the step alone, or about one target. -/
inductive KindQuestion where
  | bounds
  | fault (g : FaultTarget)
  | responseBounds (response : String)
  | response (response : String)
deriving DecidableEq

def KindQuestion.ofTarget : Option FaultTarget → KindQuestion
  | some g => .fault g
  | none => .bounds

def KindQuestion.target? : KindQuestion → Option Target
  | .bounds => none
  | .fault g => some (.fault g)
  | .responseBounds n | .response n => some (.response n)

def KindQuestion.line : KindQuestion → LineQuestion
  | .bounds => .bounds
  | .fault _ | .response _ => .target
  | .responseBounds _ => .responseBounds

inductive LineAnswer where
  | unsat
  | model (fields : List (LineField × Json))
  | undecided (kind : UndecidedVerdict) (fields : List (LineField × Json))

/-- What one prove question came to, with where it was asked. -/
inductive Report where
  /-- The initial state keeps the service's invariant `rule`, or breaks it, with the fields that show it. -/
  | initial (service rule : String) (broken : Option (List (LineField × Json)))
  | kind (service : String) (index : Nat) (step : InputStep) (q : KindQuestion) (answer : LineAnswer)

def Report.service : Report → String
  | .initial s .. | .kind s .. => s

def Report.target? : Report → Option Target
  | .initial _ r _ => some (.fault (.invariant none r))
  | .kind _ _ _ q _ => q.target?

def LineAnswer.status : LineAnswer → Status
  | .unsat => .unsat
  | .model _ => .sat
  | .undecided .. => .undecided

/-- The words a line's key adds after its target's: the input kind's step, or `initial`. -/
def Report.stepText? : Report → Option String
  | .initial .. => some "initial"
  | .kind _ _ step _ _ => some step.text

def lineKey (service : String) (target : Target) : Option String → String
  | some step => s!"{targetKey service target}/{step}"
  | none => targetKey service target

def Options.keeps (o : Options) (service : String) (target : Target) (step : Option String) : Bool :=
  match o.only with
  | some p => p.isPrefixOf (lineKey service target step)
  | none => true

inductive Item (α : Type) where
  | ready (r : Report)
  /-- A question to ask; `target` is none for a kind's bound question, which `--only` never leaves out. -/
  | ask (service : String) (target : Option Target) (a : α)
  /-- `--only` left out the question about `target` at input kind `index`. -/
  | skipped (service : String) (index : Nat) (target : Target)

@[reducible] def Target.Objects : Target → Type
  | .response _ => Nat
  | _ => Unit

structure Aimed where
  target : Target
  objects : target.Objects

structure ServiceItems (c : CheckedSpec) (sv : CheckedService c) where
  targets : List Aimed
  items : List (Item (Obligation (Except String Report)))
  scope : List (LineField × Json)
  bare : Bool
  initHolds : Bool
  firing : List Assumed
  asked : ServiceAsked sv

section
variable (solver : Solver) (c : CheckedSpec) (v : ServiceV)

def initReports (targets : List Target) : List Report :=
  let s := Step.State.init v
  let broken := Step.broken (rulesAt v.invariants s.records)
  targets.filterMap fun g => match g with
    | .fault (.invariant none r) =>
      if broken.contains r then
        let st := (stateWire s).run' {}
        some (.initial v.name r (some [(.state, st.toJson), (.rules, rulesJson broken)]))
      else some (.initial v.name r none)
    | _ => none

def lineAnswerOf (sat : List (Nat × Val) → Except String LineAnswer) : Smt.Answer → Except String LineAnswer
  | .unsat => .ok .unsat
  | .sat vs => sat vs
  | .satNoLeanValue => .ok (.undecided ⟨.unreadModel, by decide⟩ [(.gap, Json.str s!"a solver model {noLeanValue}")])
  | .solverUnknown cause => .ok (.undecided ⟨.unknown, by decide⟩ [(.cause, Json.str cause.name)])
  | .failed out => .error (solverFailed out)

def reportOf (report : LineAnswer → Report) (sat : List (Nat × Val) → Except String LineAnswer) (a : Smt.Answer) :
    Except String Report :=
  report <$> lineAnswerOf sat a

-- No e2e case gets a model Lean cannot read (`Kind.e2e`); smt-check's surrogate check gets one from z3, and this is
-- the line answer prove makes of it.
#guard match reportOf (.kind "s" 0 (.command "c") .bounds) (fun _ => .ok .unsat) .satNoLeanValue with
  | .ok (.kind _ _ _ _ (.undecided ⟨.unreadModel, _⟩ [(.gap, g)])) => g == Json.str s!"a solver model {noLeanValue}"
  | _ => false

def stepFields (chk : Checked c.P v) (s : State v) (hinv : PendingInv c.P s) (x : Input v) :
    Show (List (LineField × Json)) := do
  let r := step v s x
  let st ← stateWire s
  let inp ← inputWire x
  let aft ← match Step.settled s x with
    | some a => do pure [(LineField.after, (← stateWire a.state).toJson)]
    | none => pure []
  let (ns, outs) := outLines v (← get) x none r (step_writes chk hinv x none nofun)
  set ns
  pure ([(.state, st.toJson), (.input, inp.toJson)] ++ aft ++ [
    (.outcome, r.outcome.json), (.out, Json.arr (outs.map (·.toWire.toJson)).toArray)])

/-- Why Lean's evaluation rejects a counterexample a solver model gives to a fault target's question: its state breaks
an invariant, or its step does not end in a fault the target names. -/
def ctiRejected (g : FaultTarget) (s : State v) (x : Input v) : Option String :=
  if !(Step.invariants s).isEmpty then some "has a state whose invariants do not hold"
  else match (step v s x).outcome with
    | .halted (.fault f) =>
      if g.covers f then none else some s!"steps to {(Halt.fault f).summary}, which the target does not name"
    | o => some s!"steps to {o.summary}, not to a fault"

/-- A line for a solver model that Lean's evaluation rejects: it answers nothing, as a sat answer is not trusted. -/
def rejectedModel (why : String) : LineAnswer :=
  .undecided ⟨.unreadModel, by decide⟩ [(.gap, Json.str s!"a solver model {why}")]

def answerReport (chk : Checked c.P v) (L : Layout) (senv : ServiceEnv L v (shapes v)) (hc : v.caller.isData = true)
    (k : Nat) (here : InputStep) (q : Question L v (shapes v) senv.nT) : Smt.Answer → Except String Report :=
  let name := here.text
  reportOf (.kind v.name k here (.ofTarget q.target)) fun vs =>
    let M := modelOf vs
    match hS : (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode M L, q.input.decode M L hc with
    | some s, some x =>
      let fields : List (LineField × Json) := (stepFields c v chk s (decode_inv chk.reach hS) x).run' {}
      match q.target with
      | none => .ok (.model [])
      | some g => match ctiRejected v g s x with
        | some why => .ok (rejectedModel why)
        | none => .ok (.model fields)
    -- Unreachable while the solver answers as SMT-LIB says (`questions_decode`).
    | _, _ => .error s!"a model of {name} does not decode"

def boundReport (report : LineAnswer → Report) : Smt.Answer → Except String Report :=
  reportOf report fun _ => .ok (.model [])

def respReport (chk : Checked c.P v) (L : Layout) (senv : ServiceEnv L v (shapes v)) (hc : v.caller.isData = true)
    (resp : ResponseV v.records v.event) (k : Nat) (here : InputStep) (inp : SymInput L v (shapes v) senv.nT) :
    Smt.Answer → Except String Report :=
  let name := here.text
  reportOf (.kind v.name k here (.response resp.name)) fun vs =>
    let M := modelOf vs
    match hS : (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode M L, inp.decode M L hc,
        decodeV L v.event (M.vars (trigVar inp)) with
    | some s, some x, some tr =>
      let tr := Ty.down _ v.event_data tr
      let shown : Show (List (LineField × Json) × (LineField × Json)) := do
        let fields ← stepFields c v chk s (decode_inv chk.reach hS) x
        let trw ← wireOf v.event tr
        pure (fields, (.trigger, trw.toJson))
      let (fields, trigger) : List (LineField × Json) × (LineField × Json) := shown.run' {}
      match resp.breaks s x tr with
      | [] => .ok (rejectedModel "breaks no part of the response")
      | bs =>
        .ok (.model (fields ++ (if bs.any (·.waiting) then [trigger] else []) ++
          [(.breaks, Json.arr (bs.map (Json.str ·.tag.name)).toArray)]))
    | _, _, _ => .error s!"a model of {name} does not decode"

theorem map_mapIdx_attach {α β : Type} (l : List α) (f : Nat → {x // x ∈ l} → β) (g : β → α)
    (h : ∀ i x, g (f i x) = x.1) : (l.attach.mapIdx f).map g = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_mapIdx, h]

/-- Each input kind's step and fault questions, in the kinds' order. -/
def kindsOf (sv : CheckedService c) (only : Target → Option String → Bool) : List (KindAsked sv) :=
  (proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v)).attach.mapIdx fun k ⟨inp, hinp⟩ =>
    let step := inp.step (answerStep (shapes sv.v)) sv.source
    { inp, mem := hinp, index := k, step, place := inp.place (answerStep (shapes sv.v)) sv.source,
      keeps := fun t => only t (some step.text),
      ask := okOf _ (sv.encodes.asks inp (proveInputs_sub hinp)),
      qs := okOf _ (let ⟨_, ha⟩ := sv.encodes.asks inp (proveInputs_sub hinp); ⟨_, by unfold questions; rw [ha]; rfl⟩) }

theorem kindsOf_inputs (sv : CheckedService c) (only : Target → Option String → Bool) :
    (kindsOf c sv only).map (·.inp) = proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v) :=
  map_mapIdx_attach _ _ _ fun _ _ => rfl

/-- Each response's questions at each input kind whose step encodes. -/
def respsOf (sv : CheckedService c) (kas : List (KindAsked sv))
    (hk : kas.map (·.inp) = proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v)) : List (RespKinds sv) :=
  sv.v.responses.attach.zipIdx.map fun (⟨resp, hr⟩, j) =>
    { resp, mem := hr, index := j,
      asks := kas.map fun ka =>
        { inp := ka.inp, step := ka.step, place := ka.place, keeps := ka.keeps (.response resp.name),
          qs := let ⟨a, ha⟩ := ka.ask
            let ⟨p, hp⟩ := okOf _ (sv.encodes.resps resp hr ka.inp ka.mem a ha)
            ⟨p, a, ha, hp⟩ },
      inputs := by rw [List.map_map]; exact hk }

abbrev StepAsked (sv : CheckedService c) : Type :=
  (inp : SymInput sv.L sv.v (shapes sv.v) sv.senv.nT) × String × {a // stepAsk sv.L c.P sv.v sv.senv sv.coded inp = .ok a}

/-- Every kind's step ask. -/
def asksAll {sv : CheckedService c} (kas : List (KindAsked sv)) :
    {xs : List (StepAsked c sv) // xs.map (·.1) = kas.map (·.inp)} :=
  ⟨kas.map fun ka => ⟨ka.inp, ka.place, ka.ask⟩, by simp⟩

/-- Each behavior target's dead questions. -/
def showsOf (sv : CheckedService c) (only : Target → Option String → Bool) (behaviors : List BehaviorTarget)
    (kas : List (KindAsked sv))
    (hk : kas.map (·.inp) = proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v)) : List (ShowsAsked sv) :=
  let ⟨xs, h⟩ := asksAll c kas
  behaviors.filterMap fun g =>
    if hq : g.byQuery sv.v = false then if only (.behavior g) none then some ⟨g, hq, xs, h.trans hk⟩ else none
    else none

def serviceItems (sv : CheckedService c) (only : Target → Option String → Bool) : Except String (ServiceItems c sv) := do
  let v := sv.v
  let L := sv.L
  let rules := ruleNamesOf v
  let behaviors := dedupBy (· == ·) (Tazuna.Ir.targets v rules)
  let initHolds := (Step.invariants (Step.State.init v)).isEmpty
  let kinds := kindsOf c sv only
  let resps := respsOf c sv kinds (kindsOf_inputs c sv only)
  let mut items : List (Item (Obligation (Except String Report))) := []
  for ka in kinds do
    let k := ka.index
    let step := ka.step
    for rk in resps do
      let g := Target.response rk.resp.name
      let some ra := rk.asks[k]? | throw s!"service {v.name}: response {rk.resp.name} has no questions at input kind {k}"
      if ra.keeps then
        let (bq, tq) := ra.qs.1
        items := items ++ [.ask v.name (some g) ⟨ra.name "bound", bq.script,
            boundReport (.kind v.name k step (.responseBounds rk.resp.name))⟩,
          .ask v.name (some g) ⟨ra.name "response", tq.script,
            respReport c v (c.checked v sv.mem) L sv.senv sv.callerData rk.resp k step ra.inp⟩]
      else items := items ++ [.skipped v.name k g]
    do
      let qs := ka.qs.1.2
      let kept := qs.filter fun q => match q.target with
        | some g => ka.keeps (.fault g)
        | none => true
      items := items ++ kept.map (fun q =>
          if q.goalFalse then .ready (.kind v.name k step (.ofTarget q.target) .unsat)
          else .ask v.name (q.target.map .fault) ⟨ka.name q.target, q.script,
            answerReport c v (c.checked v sv.mem) L sv.senv sv.callerData k step q⟩) ++
        (qs.filterMap fun q => q.target.bind fun g => if kept.any (·.target == some g) then none else some (.fault g)).map
          (.skipped v.name k)
  let named : List FaultTarget := kinds.foldl (fun acc ka =>
    ka.qs.1.1.foldl (fun acc g => if acc.contains g then acc else acc ++ [g]) acc) []
  let declared := faultTargetsOf v
  let faults := declared ++ named.filter (!declared.contains ·)
  let targets : List Aimed := behaviors.map (⟨.behavior ·, ()⟩) ++ faults.map (⟨.fault ·, ()⟩) ++
    v.responses.zipIdx.map (fun (r, j) => ⟨.response r.name, j⟩) ++
    (inputPairs v).map fun (a, b) => ⟨.pair a b, ()⟩
  let init := (initReports v (targets.map (·.target))).filter fun r => r.target?.all (only · (some "initial"))
  return {
    targets
    items := init.map .ready ++ if initHolds then items else []
    scope := writtenFields sv.b
    bare := L.types.all fun (t, _) => match t with
      | .table .. | .bag _ | .list _ => false
      | _ => true
    initHolds
    firing := v.timerAssumptions
    asked :=
      { kinds, inputs := kindsOf_inputs c sv only, resps,
        shows := if initHolds then showsOf c sv only behaviors kinds (kindsOf_inputs c sv only) else [] } }
end

/-- The facts the theorem of an input kind's line on a target rests on: `line_proved` or `resp_line_proved` for a
proved line, `line_within` or `resp_line_within` for one within the bounds. -/
def Answered.LineBacked (r : Answered) (inp : SymInput r.sv.L r.sv.v (shapes r.sv.v) r.sv.senv.nT) :
    KindQuestion → ProveKind → Prop
  | .fault g, .proved => r.InitHolds ∧ inputsFit r.sv.L r.sv.v = true ∧
    (∀ i ∈ r.Kinds, BoundLine r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded False i) ∧
    FaultLine r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded g False inp
  | .fault g, .withinBounds => r.InitHolds ∧ ∀ F, F → FaultLine r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded g F inp
  | .response n, .proved => r.InitHolds ∧ inputsFit r.sv.L r.sv.v = true ∧
    (∀ i ∈ r.Kinds, BoundLine r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded False i) ∧ inp ∈ r.Kinds ∧
    ∃ resp ∈ r.sv.v.responses, resp.name = n ∧ RespLine r.sv.L r.c.P r.sv.senv r.sv.coded resp inp ∧
      RespBoundUnsat r.sv.L r.c.P r.sv.senv r.sv.coded resp inp
  | .response n, .withinBounds => r.InitHolds ∧ inp ∈ r.Kinds ∧
    ∃ resp ∈ r.sv.v.responses, resp.name = n ∧ RespLine r.sv.L r.c.P r.sv.senv r.sv.coded resp inp
  | _, _ => False

section
variable {r : Answered} {inp : SymInput r.sv.L r.sv.v (shapes r.sv.v) r.sv.senv.nT}

theorem Answered.faultLine_proved {g : FaultTarget} (h : r.LineBacked inp (.fault g) .proved) (f : Fault)
    (hf : g.covers f = true) (firing : List Assumed) (unproved : List Target) (is : List (Input r.sv.v))
    (has : ∀ a ∈ lineAssumes firing unproved (.fault g), a.Holds (Step.State.init r.sv.v) is)
    (hib : ∀ y ∈ is, r.sv.L.written.input y = true) :
    Within r.sv.L (shapes r.sv.v) (run r.sv.v (Step.State.init r.sv.v) is).1 ∧
      ∀ x, r.sv.L.written.input x = true →
        Covered r.sv.L r.c.P r.sv.v r.sv.senv inp ((run r.sv.v (Step.State.init r.sv.v) is).1.front x) x →
        (step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x).outcome ≠ .halted (.fault f) :=
  let ⟨hinit, hin, hb, hq⟩ := h
  line_proved (r.c.checked r.sv.v r.sv.mem) (r.c.equivariant r.sv.v r.sv.mem) r.sv.senv g f hf hinit r.sv.init hin hb inp hq is
    (lineAssumes_valid has) hib

theorem Answered.faultLine_within {g : FaultTarget} (h : r.LineBacked inp (.fault g) .withinBounds) (f : Fault)
    (hf : g.covers f = true) (firing : List Assumed) (unproved : List Target) (is : List (Input r.sv.v))
    (has : ∀ a ∈ lineAssumes firing unproved (.fault g), a.Holds (Step.State.init r.sv.v) is)
    (hsb : r.sv.L.written.state (run r.sv.v (Step.State.init r.sv.v) is).1 = true) (x : Input r.sv.v)
    (hxb : r.sv.L.written.input x = true)
    (hfit : StepFits r.sv.L r.c.P r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x)
    (hcov : Covered r.sv.L r.c.P r.sv.v r.sv.senv inp ((run r.sv.v (Step.State.init r.sv.v) is).1.front x) x) :
    (step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x).outcome ≠ .halted (.fault f) :=
  let ⟨hinit, hl⟩ := h
  line_within (r.c.checked r.sv.v r.sv.mem) (r.c.equivariant r.sv.v r.sv.mem) r.sv.senv g f hf hinit is
    (lineAssumes_valid has) hsb x hxb
    inp (hl _ hfit) hcov

theorem Answered.respLine_proved {n : String} (h : r.LineBacked inp (.response n) .proved) (firing : List Assumed)
    (unproved : List Target) :
    ∃ resp ∈ r.sv.v.responses, resp.name = n ∧ ∀ is,
      (∀ a ∈ lineAssumes firing unproved (.response n), a.Holds (Step.State.init r.sv.v) is) →
      (∀ y ∈ is, r.sv.L.written.input y = true) →
      Within r.sv.L (shapes r.sv.v) (run r.sv.v (Step.State.init r.sv.v) is).1 ∧
        ∀ x, r.sv.L.written.input x = true → inp.OfKind ((run r.sv.v (Step.State.init r.sv.v) is).1.front x) x →
          resp.Keeps (instFitsAt r.sv.L.count r.sv.v.machines)
            (fun tr => (embedV r.sv.L r.sv.v.event (Ty.up _ r.sv.v.event_data tr)).isSome)
            (run r.sv.v (Step.State.init r.sv.v) is).1 x :=
  let ⟨hinit, hin, hb, hm, resp, hr, hn, hq, hrb⟩ := h
  ⟨resp, hr, hn, fun is has hib =>
    resp_line_proved (r.c.checked r.sv.v r.sv.mem) (r.c.equivariant r.sv.v r.sv.mem) r.sv.senv hinit r.sv.init hin hb inp hm hq
      hrb is (lineAssumes_valid has) hib⟩

theorem Answered.respLine_within {n : String} (h : r.LineBacked inp (.response n) .withinBounds)
    (firing : List Assumed) (unproved : List Target) :
    ∃ resp ∈ r.sv.v.responses, resp.name = n ∧ ∀ (is : List (Input r.sv.v)),
      (∀ a ∈ lineAssumes firing unproved (.response n), a.Holds (Step.State.init r.sv.v) is) →
      ∀ x, inp.OfKind ((run r.sv.v (Step.State.init r.sv.v) is).1.front x) x →
      Within r.sv.L (shapes r.sv.v) (run r.sv.v (Step.State.init r.sv.v) is).1 → r.sv.L.written.input x = true →
      ((inputVals r.sv.L (r.c.checked r.sv.v r.sv.mem).callerData x).isSome ∨
        step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x =
          ⟨(run r.sv.v (Step.State.init r.sv.v) is).1, .halted (.refused .unmatched), [], []⟩) →
      (StepFits r.sv.L r.c.P r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x ∨
        BoundLine r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded False inp) →
      ((∀ tr, (embedV r.sv.L r.sv.v.event (Ty.up _ r.sv.v.event_data tr)).isSome →
        RespFits r.sv.L resp (run r.sv.v (Step.State.init r.sv.v) is).1 x tr) ∨
        RespBoundUnsat r.sv.L r.c.P r.sv.senv r.sv.coded resp inp) →
      resp.Keeps (instFitsAt r.sv.L.count r.sv.v.machines)
        (fun tr => (embedV r.sv.L r.sv.v.event (Ty.up _ r.sv.v.event_data tr)).isSome)
        (run r.sv.v (Step.State.init r.sv.v) is).1 x :=
  let ⟨hinit, hm, resp, hr, hn, hq⟩ := h
  ⟨resp, hr, hn, fun is has x hk hW hxb hx hfit hrf =>
    resp_line_within (r.c.checked r.sv.v r.sv.mem) (r.c.equivariant r.sv.v r.sv.mem) r.sv.senv hinit is
      (lineAssumes_valid has) x inp hm hq
      hk hW hxb hx hfit hrf⟩

end

/-- An input kind's line on a fault or response target, with the facts its theorem rests on. -/
structure KindLine (r : Answered) (q : KindQuestion) where
  inp : SymInput r.sv.L r.sv.v (shapes r.sv.v) r.sv.senv.nT
  step : InputStep
  kind : ProveKind
  backed : r.Trusted → r.LineBacked inp q kind

/-- The kind's line on the fault target, where each of its questions about the target is unsat: proved where every
kind's step stays within the bounds, else within the bounds. -/
def faultLine (r : Answered) (hi : r.InitHolds) {ka : KindAsked r.sv} (hka : ka ∈ r.asked.kinds) (g : FaultTarget) :
    Option (KindLine r (.fault g)) :=
  if hg : ka.targetUnsat r.ans g then
    if hb : r.asked.boundsUnsat r.ans = true ∧ r.fits = true then
      some ⟨ka.inp, ka.step, .proved, fun t =>
        ⟨hi, hb.2, r.asked.boundLines t hb.1 False,
          KindAsked.faultLine (t.1 ka hka) hg fun _ _ _ => r.asked.boundLines t hb.1 False ka.inp
            (r.asked.inputs ▸ List.mem_map_of_mem (f := (·.inp)) hka)⟩⟩
    else some ⟨ka.inp, ka.step, .withinBounds, fun t =>
      ⟨hi, fun _ hF => KindAsked.faultLine (t.1 ka hka) hg fun _ _ hq => KindAsked.boundFits hq hF⟩⟩
  else none

/-- Whether some kind's step, tracking the response's waiting trigger, may go past the bounds, or a question about
the response has no answer. -/
def RespKinds.left {c : CheckedSpec} {sv : CheckedService c} (ans : List String → Option Status) (rk : RespKinds sv) :
    Bool :=
  rk.asks.any fun ra => let st := ra.status ans; st.bound == .sat || st.bound == .undecided || st.target == .undecided

/-- The kind's line on the response, where its target question is unsat: proved where every kind's step stays within
the bounds and so does this kind's step tracking the trigger, else within them. -/
def respLine (r : Answered) (hi : r.InitHolds) {rk : RespKinds r.sv} (hrk : rk ∈ r.asked.resps)
    {ra : RespAsked rk.resp} (hra : ra ∈ rk.asks) : Option (KindLine r (.response rk.resp.name)) :=
  have hm : ra.inp ∈ r.Kinds := by
    rw [Answered.Kinds, ← rk.inputs]; exact List.mem_map_of_mem (f := (·.inp)) hra
  if ht : (ra.status r.ans).target = .unsat then
    if hb : r.asked.boundsUnsat r.ans = true ∧ r.fits = true ∧ rk.left r.ans = false ∧
        (ra.status r.ans).bound = .unsat then
      some ⟨ra.inp, ra.step, .proved, fun t =>
        have hr := RespAsked.reads (t.2.1 rk hrk ra hra)
        ⟨hi, hb.2.1, r.asked.boundLines t hb.1 False, hm, rk.resp, rk.mem, rfl, hr.1 ht, hr.2 hb.2.2.2⟩⟩
    else some ⟨ra.inp, ra.step, .withinBounds, fun t =>
      ⟨hi, hm, rk.resp, rk.mem, rfl, (RespAsked.reads (t.2.1 rk hrk ra hra)).1 ht⟩⟩
  else none

def lineOf (spec : SpecV) (m : RunModel) (unproved : List Target) (r : Answered)
    (kindLine : Nat → (q : KindQuestion) → Option (KindLine r q)) (whole : List (LineField × Json))
    (firing : List Assumed) (rep : Report) :
    Except String (Option (Kind × List (LineField × Json))) :=
  let head (g : Target) (step : Option String) := (.service, Json.str rep.service) :: aimed g step
  match rep with
  | .initial _ rule none => .ok (some (.prove .notViolated, head (.fault (.invariant none rule)) rep.stepText?))
  | .initial _ rule (some fields) =>
    .ok (some (.prove .violated, head (.fault (.invariant none rule)) rep.stepText? ++ fields))
  | .kind _ k step q answer =>
    let stepped (g : Target) (step : InputStep) := head g (some step.text) ++ [(.step, step.json), assumes g]
    match q, answer with
    | _, .undecided kind fields => .ok (some (undecided kind q.line q.target? ((.step, step.json) :: fields)))
    | .bounds, _ | .responseBounds _, _ => .ok none
    | .fault g, .unsat => backed k (.fault g) (Target.fault g) stepped
    | .response n, .unsat => backed k (.response n) (Target.response n) stepped
    | .fault g, .model fields => .ok (some (.prove .unproved, stepped (.fault g) step ++ fields))
    | .response n, .model fields => .ok (some (.prove .unproved, stepped (.response n) step ++ fields))
where
  aimed (g : Target) (step : Option String) : List (LineField × Json) :=
    [targetField spec rep.service g, (.only, Json.str (lineKey rep.service g step))]
  backed (k : Nat) (q : KindQuestion) (g : Target) (stepped : Target → InputStep → List (LineField × Json)) :
      Except String (Option (Kind × List (LineField × Json))) :=
    match kindLine k q with
    | some l => match l.kind with
      | .proved => .ok (some (.prove .proved, stepped g l.step))
      | .withinBounds => .ok (some (.prove .withinBounds, stepped g l.step ++ [m.field whole]))
      | _ => .error s!"service {rep.service}, {g.key}: an input kind's line is neither proved nor within the bounds"
    | none => .error s!"service {rep.service}, {g.key}: an unsat answer at input kind {k} reads as no line"
  undecided (k : UndecidedVerdict) (q : LineQuestion) (g? : Option Target) (fields : List (LineField × Json)) :
      Kind × List (LineField × Json) :=
    (.undecided k.1, m.undecided (.undecided k.1) ([(.service, Json.str rep.service),
      (.stage, Json.str Stage.prove.ctorName), (.question, Json.str q.ctorName)] ++
      g?.toList.flatMap (aimed · rep.stepText?) ++ fields))
  assumes (g : Target) : LineField × Json := assumesField (lineAssumes firing unproved g)

inductive Route where
  | prove
  | explore
  | search
deriving DecidableEq

/-- Whether prove judges the target by input kinds' lines. -/
def Target.stepped : Target → Bool
  | .fault _ | .response _ => true
  | _ => false

section
/-- A target of each kind, to hold `Tazuna.Verdict.finalBasis` to the kinds prove's verdicts admit. -/
private def sampleTarget : Target.Tag → Target
  | .fault => .fault .cascade
  | .response => .response ""
  | .behavior => .behavior (.event none)
  | .pair => .pair (.command "" none) (.command "" none)

#guard Target.Tag.all.all fun t =>
  (Tazuna.Verdict.finalBasis t (.prove ⟨.proved, by decide⟩)).isSome == (sampleTarget t).stepped &&
    (Tazuna.Verdict.finalBasis t (.prove ⟨.withinBounds, by decide⟩)).isSome == (sampleTarget t).stepped
end

/-- prove's verdict on the target `t`: each kind says which targets it can be of, and a verdict a theorem gives
carries what prove read and the facts that theorem rests on, given that the answers it read are Z3's. -/
inductive ProveVerdict (t : Target) where
  | proved (h : t.stepped = true) (r : Answered) (backed : r.Trusted → r.Proves t)
  | withinBounds (h : t.stepped = true) (r : Answered) (backed : r.Trusted → r.ProvesWithin t)
  | violated (h : (t matches .fault _) = true)
  | unproved (h : t.stepped = true)
  /-- The initial state breaks another invariant, so prove asked no step question about `t`. -/
  | unasked (h : t.stepped = true)
  /-- A question about `t` or a kind's bound question has no answer, and none about `t` has a model. -/
  | undecided (h : (t matches .pair ..) = false) (k : UndecidedVerdict)
  | unreachable (h : (t matches .behavior _) = true) (r : Answered) (backed : r.Trusted → r.ShowsDead t)
  | unreachableWithinBounds (h : (t matches .behavior _) = true) (r : Answered)
    (backed : r.Trusted → r.ShowsDeadWithin t)
  /-- prove did not show the behavior target `t` unreachable. -/
  | notUnreachable (h : (t matches .behavior _) = true)

def ProveVerdict.verdict {t : Target} : ProveVerdict t → Verdict
  | .proved .. => .prove ⟨.proved, by decide⟩
  | .withinBounds .. => .prove ⟨.withinBounds, by decide⟩
  | .violated _ => .prove ⟨.violated, by decide⟩
  | .unproved _ => .prove ⟨.unproved, by decide⟩
  | .unasked _ => .prove ⟨.unasked, by decide⟩
  | .undecided _ k => .undecided k
  | .unreachable .. => .prove ⟨.unreachable, by decide⟩
  | .unreachableWithinBounds .. => .prove ⟨.unreachableWithinBounds, by decide⟩
  | .notUnreachable _ => .prove ⟨.notUnreachable, by decide⟩

/-- The stage that judges the target after prove. A target prove judges by input kinds' lines goes on only with a
verdict that leaves it open (`Target.route_open`), so a later stage's line never stands where prove printed none. -/
def Target.route : (t : Target) → Option (ProveVerdict t) → Route
  | _, some (.proved ..) | _, some (.violated _) | _, some (.unreachable ..) => .prove
  | .fault _, some (.withinBounds ..) | .behavior _, some (.unreachableWithinBounds ..) => .explore
  | .fault _, some _ | .behavior _, _ => .search
  | .response _, some _ | .pair .., _ => .explore
  | .fault _, none | .response _, none => .prove

/-- Whether prove's verdict leaves the target open: within the bounds, whose later lines speak within them too, or a
kind that keeps the command undecided. -/
def ProveVerdict.open {t : Target} (v : ProveVerdict t) : Bool :=
  v matches .withinBounds .. || v.verdict.kind.exit matches .undecided

theorem Target.route_open {t : Target} {v : Option (ProveVerdict t)} (hs : t.stepped = true) (h : t.route v ≠ .prove) :
    ∃ p, v = some p ∧ p.open = true := by
  cases t <;> simp [Target.stepped] at hs <;> rcases v with _ | p <;> simp [Target.route] at h ⊢ <;>
    cases p <;> simp_all [ProveVerdict.open, ProveVerdict.verdict, Verdict.kind, Kind.exit]

structure Proved extends Aimed where
  verdict : Option (ProveVerdict target)

structure Run where
  cm : CheckedModel
  name : String
  /-- The IR the run loaded, whose printed text keys the answer cache (`programKey`). -/
  ir : Trace.Wire
  opts : Options
  solver : Solver

def Run.rm (r : Run) : RunModel := ⟨r.name, r.cm.model⟩

/-- The fields of a target's line that say what its verdict rests on: the scope and the assumptions. `Target.final`
repeats them from the line whose verdict it repeats. -/
def restsOf (fields : List (LineField × Json)) : List (LineField × Json) :=
  fields.filter fun (f, _) => f == .scope || f == .assumes

structure StageOut where
  /-- Each target's verdict, with what the line that gave it rests on (`restsOf`). -/
  verdicts : List (String × Target × Verdict × List (LineField × Json))

structure Proven where
  services : List (String × List Proved)
  /-- The `Undecided` lines prove printed, one per question it left undecided, a behavior target's step questions
  counting as one. -/
  undecided : Nat
  /-- What each line prove printed rests on (`restsOf`), by its kind, under the target it is about or, for an
  undecided line, each target whose verdict it gave. -/
  rests : List (String × Target × Kind × List (LineField × Json))
  inputs : List String
  cache : Dir.Place

def Report.status? : Report → Option Status
  | .kind _ _ _ _ a => some a.status
  | .initial .. => none

/-- The part of the answer cache's key that names the program: the IR's printed text, which no two programs share, so
two programs never share a cached answer. -/
def programKey (ir : Trace.Wire) : { s : String // ∀ {j j' : Trace.Wire} {p p' : Surface.Program},
    Surface.readProgram j = .ok p → Surface.readProgram j' = .ok p' → j.print = s → j'.print = s → p = p' } :=
  ⟨ir.print, fun h h' e e' => Surface.readProgram_print_inj h h' (e.trans e'.symm)⟩

def proveStage (r : Run) (explores : Bool) : CliM (Option Proven) := do
  let { cm, opts, solver, .. } := r
  let c := cm.checked
  let rm := r.rm
  let engine ← IO.asTask (prio := .dedicated) do return Sha256.hex (← IO.FS.readBinFile (← IO.appPath))
  let z3 ← IO.asTask (prio := .dedicated) solver.digest
  let mut scopes : List ((sv : CheckedService c) × ServiceItems c sv) := []
  for sv in cm.services do
    match serviceItems c sv (opts.keeps sv.v.name) with
    | .ok r => scopes := scopes ++ [⟨sv, r⟩]
    | .error m => return ← stop m
  if let some kept := opts.only then
    let asks : Item (Obligation (Except String Report)) → Bool
      | .ready r => r.target?.isSome
      | .ask _ t _ => t.isSome
      | .skipped .. => false
    let judged (s : String) (t : Target) : Bool := match t with
      | .pair .. => explores && opts.keeps s t none
      | _ => opts.keeps s t none
    unless scopes.any fun ⟨sv, sc⟩ => !sc.asked.shows.isEmpty || sc.items.any asks ||
        sc.targets.any (judged sv.v.name ·.target) do
      let names := scopes.flatMap fun ⟨sv, sc⟩ =>
        ((sc.targets.map (·.target)).filter fun t => match t with | .pair .. => false | _ => true).map fun t =>
          lineKey sv.v.name t none
      let such := match names with
        | n :: _ => s!", such as {n}"
        | [] => ""
      printLine (.usage .arguments) [(.message, Json.str s!"--only {kept} keeps no target, so the run would judge \
        nothing: a key reads as <service>/<target>, as a line's only field prints it{such}")]
      return none
  let cache := Dir.Target.build.at "prove-cache" / (← IO.ofExcept (← IO.wait z3))
  let inputs := [← IO.ofExcept (← IO.wait engine), Sha256.hex (programKey r.ir).1.toUTF8, r.name]
  let mut names : Std.HashSet (List String) := {}
  let mut questions : Array Job := #[]
  let mut placed : Array (Item (List String × IO.Ref (Option (Except String Report)))) := #[]
  let mut deads : Array (String × BehaviorTarget × IO.Ref (Option (Except String Smt.Answer))) := #[]
  for ⟨sv, sc⟩ in scopes do
    let s := sv.v.name
    for sh in sc.asked.shows do
      let mut asks := []
      for ⟨inp, step, a⟩ in sh.asks do
        let name := ["shows", s, (Target.behavior sh.target).key, step]
        if names.contains name then return ← stop s!"two questions are named {name}"
        names := names.insert name
        asks := asks ++ [(name, Thunk.mk fun _ => showsAsk sv.L sh.target c.P inp a.1)]
      let (j, r) ← Job.of (answerAll solver cache inputs asks)
      questions := questions.push j
      deads := deads.push (s, sh.target, r)
  for ⟨_, sc⟩ in scopes do
    for it in sc.items do
      match it with
      | .ready r => placed := placed.push (.ready r)
      | .skipped s k g => placed := placed.push (.skipped s k g)
      | .ask s g o =>
        if names.contains o.name then return ← stop s!"two questions are named {o.name}"
        names := names.insert o.name
        let (j, r) ← Job.of do pure (o.read (← solver.ask cache (directKey inputs o.name) o.script))
        questions := questions.push j
        placed := placed.push (.ask s g (o.name, r))
  unless ← runAll solver opts.jobs questions do return none
  let mut reports : List Report := []
  let mut answered : Std.HashMap (List String) Report := {}
  for p in placed do
    match p with
    | .ready r => reports := reports ++ [r]
    | .skipped .. => pure ()
    | .ask _ _ (n, r) =>
      match ← r.get with
      | some (.ok r) =>
        reports := reports ++ [r]
        answered := answered.insert n r
      | some (.error m) => return ← stop m
      | none => return ← stop "a question's job never ran"
  -- What each behavior target's dead questions came to together.
  let mut deadOf : List (String × BehaviorTarget × Smt.Answer) := []
  for (s, g, r) in deads do
    match ← r.get with
    | some (.ok d) => deadOf := deadOf ++ [(s, g, d)]
    | some (.error m) => return ← stop m
    | none => return ← stop "a question's job never ran"
  if let some (s, at_) := reports.findSome? (fun r => match r with
      | .kind s _ step .bounds (.model _) | .kind s _ step (.responseBounds _) (.model _) =>
        if (scopes.find? (·.1.v.name == s)).any (·.2.bare) then some (s, step.text) else none
      | _ => none) then
    return ← stop s!"service {s}, {at_}: a step left the bounds of a layout with no collection"
  let ans (n : List String) : Option Status := (answered[n]?).bind Report.status?
  let mut undecided := 0
  let mut rests : Array (String × Target × Kind × List (LineField × Json)) := #[]
  let mut judged :
    List (String × Answered × List Assumed × List (LineField × Json) × Option UndecidedVerdict × List Proved) := []
  for ⟨sv, sc⟩ in scopes do
    let s := sv.v.name
    let sa := sc.asked
    let ar : Answered :=
      ⟨sv, sa, ans, fun g => (deadOf.find? fun (s', g', _) => s' == s && g' == g).any (·.2.2 matches .unsat)⟩
    let rs := reports.filter (·.service == s)
    let ks := (sa.statuses ans).map (·.2)
    let undecidedOf (r : Report) : Option UndecidedVerdict := match r with
      | .kind _ _ _ _ (.undecided k _) => some k
      | _ => none
    -- The report an undecided verdict on `t` comes from, by its place in `rs`, with its kind: the first undecided one
    -- among `t`'s questions and the kinds' bound questions. That report's line gives `Target.final` its rests.
    let source (t : Target) : Option (Nat × UndecidedVerdict) := rs.zipIdx.findSome? fun (r, i) =>
      if r.target? == some t || r matches .kind _ _ _ .bounds _ then (undecidedOf r).map (i, ·) else none
    -- The undecided verdict a kind's open bound question gives a behavior target whose dead questions are all unsat.
    let bound? := rs.findSome? fun r => if r matches .kind _ _ _ .bounds _ then undecidedOf r else none
    let verdict : (t : Target) → Option (ProveVerdict t) := fun t =>
      if rs.any (fun | .initial _ rule (some _) => t == .fault (.invariant none rule) | _ => false) then
        match t with
        | .fault _ => some (.violated rfl)
        | _ => none
      else if hi : (Step.invariants (Step.State.init sv.v)).isEmpty then
        have hinit : ar.InitHolds := List.isEmpty_iff.1 hi
        match t with
        | .fault g =>
          match h : faultVerdict g ar.fits ((sa.statuses ans).map (·.2)) with
          | .proved => some (.proved rfl ar fun t => ⟨hinit, _, sa.read t, h⟩)
          | .withinBounds => some (.withinBounds rfl ar fun t => ⟨hinit, _, _, sa.read t, h⟩)
          | .unproved => some (.unproved rfl)
          | .skipped => none
          | .undecided => (source (.fault g)).map (.undecided rfl ·.2)
        | .response n =>
          match hf : sa.resps.attach.find? (·.1.resp.name == n) with
          | none => none
          | some ⟨rk, hrk⟩ =>
            have hn : rk.resp.name = n := by simpa using List.find?_some hf
            let rsl := rk.asks.map fun ra => (ra.inp, ra.status ans)
            match h : responseVerdict (rsl.map (·.2)) ar.fits ((sa.statuses ans).map (·.2)) with
            | .proved => some (.proved rfl ar fun t =>
              ⟨hinit, rk.resp, rk.mem, hn, _, _, sa.read t, RespKinds.read t hrk, h⟩)
            | .withinBounds => some (.withinBounds rfl ar fun t =>
              ⟨hinit, rk.resp, rk.mem, hn, _, _, _, sa.read t, RespKinds.read t hrk, h⟩)
            | .unproved => some (.unproved rfl)
            | .skipped => none
            | .undecided => (source (.response n)).map (.undecided rfl ·.2)
        | .behavior _ | .pair .. => none
      else match t with
        | .fault _ | .response _ => some (.unasked rfl)
        | .behavior _ | .pair .. => none
    let proveds := sc.targets.map fun a =>
      ({ toAimed := a, verdict := verdict a.target } : Proved)
    let unproved := (proveds.filter fun p => match p.verdict with
      | some (.proved ..) | some (.withinBounds ..) => false
      | _ => true).map (·.target)
    let kindLine (k : Nat) : (q : KindQuestion) → Option (KindLine ar q) := fun q =>
      if hi : (Step.invariants (Step.State.init sv.v)).isEmpty then
        have hinit : ar.InitHolds := List.isEmpty_iff.1 hi
        match q with
        | .fault g => match sa.kinds.attach[k]? with
          | some ⟨_, hka⟩ => faultLine ar hinit hka g
          | none => none
        | .response n => match hf : sa.resps.attach.find? (·.1.resp.name == n) with
          | some ⟨rk, hrk⟩ =>
            have hn : rk.resp.name = n := by simpa using List.find?_some hf
            match rk.asks.attach[k]? with
            | some ⟨_, hra⟩ => hn ▸ respLine ar hinit hrk hra
            | none => none
          | none => none
        | _ => none
      else none
    for (r, i) in rs.zipIdx do
      match lineOf c.spec rm unproved ar kindLine sc.scope sc.firing r with
      | .ok (some (kind, fields)) =>
        -- An undecided line gives its rests to the targets whose verdict it gave; any other, to its own target.
        let gives := if kind matches .undecided _ then
            (sc.targets.map (·.target)).filter fun t => (source t).map (·.1) == some i
          else r.target?.toList
        rests := rests ++ gives.toArray.map (s, ·, kind, restsOf fields)
        if kind matches .undecided _ then undecided := undecided + 1
        printLine kind fields
      | .ok none => pure ()
      | .error m => return ← stop m
    let broken := Step.broken (rulesAt sv.v.invariants (Step.State.init sv.v).records)
    for p in proveds do
      if p.verdict matches some (.unasked _) && opts.keeps s p.target none then
        let fields := (.service, Json.str s) :: targetFields c.spec s p.target ++ [(.rules, rulesJson broken)]
        rests := rests.push (s, p.target, .prove .unasked, restsOf fields)
        printLine (.prove .unasked) fields
    -- A target a later stage judges carries a prove line that leaves it open (`Target.route_open`), which the exit
    -- code then reads: the line of its verdict's kind.
    for p in proveds do
      if p.target.stepped && opts.keeps s p.target none then
        match p.verdict with
        | none => return ← stop s!"service {s}, {p.target.key}: prove kept the target and gave it no verdict"
        | some v =>
          if p.target.route p.verdict != .prove && !(v matches .withinBounds ..) &&
              !rests.any (fun (s', t, k, _) => s' == s && t == p.target && k.name == v.verdict.kind.name) then
            return ← stop s!"service {s}, {p.target.key}: prove sends the target on with no {v.verdict.kind.name} line"
    judged := judged ++ [(s, ar, sc.firing, sc.scope, bound?, proveds)]
  -- Each behavior target's verdict from its dead questions, where none has a model: unreachable where all were unsat
  -- and no bound question is open, else undecided, by the dead question with no answer or the open bound question.
  let mut dead : List (String × (g : BehaviorTarget) × ProveVerdict (.behavior g)) := []
  for (s, g, a) in deadOf do
    let some (_, ar, firing, scope, bound?, _) := judged.find? (·.1 == s)
      | return ← stop s!"service {s} has dead questions and no scope"
    let some ⟨sh, hsh⟩ := ar.asked.shows.attach.find? (·.1.target == g)
      | return ← stop s!"service {s}: dead questions of {(Target.behavior g).key} that it never asked"
    match lineAnswerOf (fun _ => .ok (.model [])) a, bound? with
    | .error m, _ => return ← stop m
    | .ok (.model _), _ => pure ()
    | .ok (.undecided k fields), _ =>
      let fields := rm.undecided (.undecided k.1) ([(.service, Json.str s), (.stage, Json.str Stage.prove.ctorName),
        (.question, Json.str LineQuestion.shows.ctorName)] ++ targetFields c.spec s (.behavior g) ++ fields)
      rests := rests.push (s, .behavior g, .undecided k.1, restsOf fields)
      undecided := undecided + 1
      printLine (.undecided k.1) fields
      dead := dead ++ [(s, ⟨g, .undecided rfl k⟩)]
    | .ok .unsat, some k => dead := dead ++ [(s, ⟨g, .undecided rfl k⟩)]
    | .ok .unsat, none =>
      if hd : ar.dead sh.target = true then
        let some ⟨_, hinit⟩ := (if hi : (Step.invariants (Step.State.init ar.sv.v)).isEmpty then
            some ⟨(), List.isEmpty_iff.1 hi⟩ else none : Option {_u : Unit // ar.InitHolds})
          | return ← stop s!"service {s} asked dead questions from an initial state that breaks an invariant"
        let fields := (.service, Json.str s) :: targetFields c.spec s (.behavior sh.target) ++ [
          assumesField (deadAssumes firing)]
        if hb : ar.asked.boundsUnsat ar.ans = true ∧ ar.fits = true then
          rests := rests.push (s, .behavior sh.target, .prove .unreachable, restsOf fields)
          printLine (.prove .unreachable) fields
          dead := dead ++ [(s, ⟨sh.target, .unreachable rfl ar fun t =>
            ⟨hinit, sh.byQuery, hb.2, sh.showsLine (t.2.2 sh hsh) hd (ar.asked.boundLines t hb.1 False)⟩⟩)]
        else
          rests := rests.push
            (s, .behavior sh.target, .prove .unreachableWithinBounds, restsOf (fields ++ [rm.field scope]))
          printLine (.prove .unreachableWithinBounds) (fields ++ [rm.field scope])
          dead := dead ++ [(s, ⟨sh.target, .unreachableWithinBounds rfl ar fun t =>
            ⟨hinit, sh.byQuery, fun _ hF => sh.showsLine (t.2.2 sh hsh) hd (sh.boundFits hF)⟩⟩)]
      else return ← stop s!"service {s}: the dead questions of {(Target.behavior g).key} are unsat and read as not dead"
  let services := judged.map fun (s, _, _, _, _, proveds) => (s, proveds.map fun p => match p with
    | ⟨⟨.behavior g, objects⟩, _⟩ =>
      match dead.findSome? fun (s', ⟨g', v⟩) => if s' == s then if h : g' = g then some (h ▸ v) else none else none with
      | some v => ⟨⟨.behavior g, objects⟩, some v⟩
      | none => ⟨⟨.behavior g, objects⟩, some (.notUnreachable rfl)⟩
    | p => p)
  for (s, proveds) in services do
    for p in proveds do
      if p.verdict matches some (.notUnreachable _) && opts.keeps s p.target none then
        printLine (.prove .notUnreachable) ((.service, Json.str s) :: targetFields c.spec s p.target)
  return some { services, undecided, rests := rests.toList, inputs, cache }

end Tazuna.Cli
