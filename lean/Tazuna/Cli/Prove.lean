import Tazuna.Cli.Run
import Tazuna.Trace.Run
import Tazuna.Smt.Prove
import Tazuna.Semantics.After
import Tazuna.Smt.ServiceLayout
import Tazuna.Semantics.CommuteOrders
import Tazuna.Smt.Commute
import Tazuna.Smt.Dead
import Tazuna.Smt.RespStepThm
import Tazuna.Ir.Canonical
import Tazuna.Ir.Content
import Tazuna.Smt.CommuteVerdict
import Tazuna.Smt.ResponseVerdict
import Tazuna.Semantics.FaultCover

/-! The `prove` command: for each target of each service, the base case by evaluating the initial state and one
question per input kind for the step, one line per question. A response is a target too: its target question per input
kind (`respQuestions`) asks whether the step breaks one of the three facts the induction over steps rests on, and its
bound question whether the response's functions can miss their slots there. -/

namespace Tazuna.Cli

open Lean (Json)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

def Target.isInvariant : Target → Bool
  | .fault (.invariant ..) => true
  | _ => false

/-- Wire forms of values, naming ids in order of appearance; a value without a wire form shows as null. -/
abbrev Show := StateM Names

-- A report shows a value without a wire form (an outside id whose name another id has) as null.
set_option linter.tazuna.silentDefault false in
def wireOf (T : List TypeDecl) (t : Ty) (x : t.den0) : Show Wire := do
  let (ns, w) := (← get).enc T t x
  set ns
  pure (w.getD .null)

def stateWire (T : List TypeDecl) {v : ServiceV} (s : State v) : Show Wire := do
  let records ← wireOf T v.records s.records
  let machines ← s.machines.toSigma.mapM fun ⟨m, insts⟩ => do
    let is ← insts.mapM fun i => do
      pure (Wire.obj [("key", ← wireOf T m.key i.key), ("state", ← wireOf T m.state i.state)])
    pure (m.name, Wire.arr is)
  let pending ← s.pending.mapM fun p => do
    pure (Wire.obj [("id", .num p.id), ("external", .str p.external), ("name", .str p.request.name),
      ("input", ← wireOf T p.request.input p.request.value)])
  pure (.obj [("records", records), ("machines", .obj machines), ("pending", .arr pending), ("now", .num s.now),
    ("fresh", .num s.fresh), ("nextId", .num s.nextId)])

def inputWire (T : List TypeDecl) {v : ServiceV} : Input v → Show Wire
  | .command i caller input => do
    let x := v.commands.get i
    pure (.obj [("command", .str x.name), ("caller", ← wireOf T v.caller caller), ("input", ← wireOf T x.input input)])
  | .query i caller input => do
    let q := v.queries.get i
    pure (.obj [("query", .str q.name), ("caller", ← wireOf T v.caller caller), ("input", ← wireOf T q.input input)])
  | .answer to ⟨t, value⟩ => do pure (.obj [("answer", .num to), ("value", ← wireOf T t value)])
  | .event i value => do
    let x := v.subscribes.get i
    pure (.obj [("event", .str x.name), ("value", ← wireOf T x.event value)])
  | .clock time none => pure (.obj [("clock", .num time)])
  | .clock time (some t) => do
    let m := v.machines.get t.machine
    pure (.obj [("clock", .num time), ("machine", .str m.name), ("key", ← wireOf T m.key t.key)])

/-- The rules of the target the state `s` breaks, by the spec's functions. -/
def brokenAt {v : ServiceV} (s : State v) : FaultTarget → List String
  | .invariant none _ => broken (v.invariants.fn (s.records, ()))
  | .invariant (some name) _ => s.machines.toSigma.flatMap fun ⟨m, insts⟩ =>
    if m.name = name then insts.flatMap fun i => broken (m.invariants.fn (.inl (s.records, i.key, i.state, s.now, ()), ()))
    else []
  | _ => []

/-- What a line's question is about: the initial state, an input kind by its index in `proveInputs` and its text, or
a commute place by its index in `ServiceItems.places` and its target's text. -/
inductive LineStep where
  | init
  | kind (index : Nat) (text : String)
  | commute (place : Nat) (text : String)

def LineStep.text : LineStep → String
  | .init => "init"
  | .kind _ t | .commute _ t => t

/-- The name `--only` reads a line by: the service, the target and, for a question about one step, the step, joined
by `/`. -/
def lineKey (service : String) (target : Target) : Option LineStep → String
  | some step => s!"{service}/{target.text}/{step.text}"
  | none => s!"{service}/{target.text}"

/-- Whether `--only` keeps the line of the service, target and step: its prefix starts the line's `lineKey`. -/
def Options.keeps (o : Options) (service : String) (target : Target) (step : Option LineStep) : Bool :=
  match o.only with
  | some p => p.isPrefixOf (lineKey service target step)
  | none => true

def LineStep.index? : LineStep → Option Nat
  | .kind k _ => some k
  | _ => none

/-- One line of the report, with what decides the verdicts of the targets it is about. -/
inductive Report where
  /-- The question about `target` (none: the bound question) of `step` was unsat. -/
  | unsat (service : String) (step : LineStep) (target : Option Target)
  /-- A state that breaks the target (the initial state), or a state of the right shape and an input whose step breaks
  it. -/
  | violated (service : String) (step : LineStep) (target : Target) (fields : List (String × Json))
  /-- A state of the right shape whose step of the kind leaves the bounds. -/
  | boundReached (service : String) (step : LineStep)
  /-- Whether a state of the right shape has a step of the kind that makes the functions of the response `target`
  miss their slots, as its bound question answered. -/
  | respBound (service : String) (step : LineStep) (target : Target) (reached : Bool)
  /-- No verdict: the solver's, or a gap of the encoding. -/
  | undecided (kind : Kind) (service : String) (step : LineStep) (target : Option Target) (fields : List (String × Json))

/-- A line of the report in its place: known at once, or the answer to a question about the service's target (none:
a bound question). -/
inductive Item where
  | ready (r : Report)
  | ask (service : String) (target : Option Target) (o : Obligation (Except String Report))
  /-- A question `--only` leaves out: it prints nothing, and its target is not proved. -/
  | skipped (service : String) (step : LineStep) (target : Target)

/-- A dead-target question family: one of the behavior targets and, per input kind, its place (`SymInput.place`) and the
question whether its step shows a class the target aims at (`showsAsk`), none where the code or the kind's terms rule
it out. The question is built only when its family's job needs it, so a cached answer builds none. -/
structure ShowsItem where
  target : BehaviorTarget
  asks : List (String × Thunk (Option TypedScript))

/-- What `prove` asks of one service, and its targets. -/
structure ServiceItems where
  /-- Every target of the service, once, in the order its later lines print: each behavior target, each target a
  fault breaks (`faultTargetsOf`, then any other an input kind's step names), each response, each commute target
  and each pair of input kinds. A target no input kind's step can break is in it with no question about it. -/
  targets : List Target
  items : List Item
  /-- The dead-target questions, empty where an input kind's questions have a gap or the initial state breaks an
  invariant: `unshown_within` rests on every kind's questions and on the initial state's invariants. -/
  shows : List ShowsItem
  /-- The bounds of the service's scope (`scopeBounds`). -/
  scope : List Json
  /-- The bounds the service's inputs can go past (`inputBounds`). -/
  inputScope : List Json
  /-- How many input kinds `proveInputs` gives, whose bound questions keep every state a run reaches within the bounds. -/
  kinds : Nat
  /-- The input kinds whose questions' encoding has a gap, by index. -/
  gapKinds : List Nat
  /-- Whether every value an input carries fits the slots and the initial state does (`proved_sound`). -/
  fits : Bool
  /-- Whether the initial state keeps every invariant, which every theorem behind a step line starts from; where it
  does not, `items` holds only the `init` lines. -/
  initHolds : Bool
  /-- Each commute target with an own kind that only a send whose handle or `on_answer` is not written in place
  makes, with those kinds: such a send stands for every handle or site of its type, so no send may make the kind. -/
  widened : List (Target × List OwnName)
  /-- Each commute place, by the index its lines carry: its target, and whether it gets no question
  (`Layout.commuteAsk`, `CommuteOk`). Kinds of one content share their names, so places can share a target. -/
  places : List (Target × Bool)
  /-- How late the service's machines fire their timers (`ServiceV.firingTexts`), which every step line assumes. -/
  firing : List String

section
variable (solver : Solver) (c : CheckedSpec) (v : ServiceV)

/-- The base case: the initial state breaks no rule of a service invariant target. Machines have no instances
there. -/
def initReports (targets : List Target) : List Report :=
  let s := Step.State.init v
  let broken := Step.broken (v.invariants.fn (s.records, ()))
  targets.filterMap fun g => match g with
    | .fault (.invariant none r) =>
      if broken.contains r then
        let st := (stateWire c.T s).run' {}
        some (.violated v.name .init g [("from", Json.str "init"), ("state", st.toJson),
          ("violated", Json.arr ((nameSet broken).map Json.str).toArray)])
      else some (.unsat v.name .init (some g))
    | _ => none

/-- The report of a question's answer: an unknown answer or a model with no Lean value is undecided and a failed
solver an engine fault for every question; `unsat` and a model are the question's own. -/
def reportOf (service : String) (step : LineStep) (target : Option Target) (unsat : Report)
    (sat : List (Nat × Val) → Except String Report) : Smt.Answer → Except String Report
  | .unsat => .ok unsat
  | .sat vs => sat vs
  | .satNoLeanValue =>
    .ok (.undecided (.undecided .unencodable) service step target [("gap", Json.str s!"a solver model {noLeanValue}")])
  | .solverUnknown cause => .ok (.undecided (.undecided .unknown) service step target [("cause", Json.str cause.name)])
  | .failed out => .error (solverFailed out)

-- A step that does not reach its end shows no state after it; out lines without a wire form show as none.
set_option linter.tazuna.silentDefault false in
/-- A step's fields in a line: the state, the input, the state after it, its outcome and its out lines. -/
def stepFields (s : State v) (x : Input v) (r : Result v) (after : Option (Acc v)) :
    Show (List (String × Json)) := do
  let st ← stateWire c.T s
  let inp ← inputWire c.T x
  let aft ← match after with
    | some a => do pure (← stateWire c.T a.state).toJson
    | none => pure Json.null
  let (ns, outs) := outLines c.T v (← get) x none r
  set ns
  pure [("from", Json.str "validState"), ("state", st.toJson), ("input", inp.toJson), ("after", aft),
    ("outcome", r.outcome.json), ("out", Json.arr ((outs.getD []).map (·.toWire.toJson)).toArray)]

-- A step that does not reach its invariant check shows no rules broken there.
set_option linter.tazuna.silentDefault false in
def answerReport (L : Layout) (senv : ServiceEnv L v (shapes v)) (hc : v.caller.isData = true) (here : LineStep)
    (q : Question v (shapes v) senv.nT) : Smt.Answer → Except String Report :=
  let name := here.text
  reportOf v.name here (q.target.map .fault) (.unsat v.name here (q.target.map .fault)) fun vs =>
    let M := modelOf vs
    match (SymState.vars (v := v) 0).decode M L c.T (shapes v), q.input.decode M L hc with
    | some s, some x =>
      let r := step c.T v s x
      let after := Step.settled c.T s x
      let fields : List (String × Json) := (stepFields c v s x r after).run' {}
      match q.target with
      | none => .ok (.boundReached v.name here)
      | some g =>
        let violated := match g, r.outcome with
          | .invariant .., _ => (after.map fun (a : Acc v) => brokenAt a.state g).getD []
          | _, .fault (.ensures _ ns) => ns
          | _, .fault (.invalidEffect _ (.inadmissible (.rules rs))) => rs
          | _, _ => []
        .ok (.violated v.name here (.fault g) (fields ++ [("violated", Json.arr ((nameSet violated).map Json.str).toArray)]))
    -- Unreachable while the solver answers as SMT-LIB says (`questions_decode`).
    | _, _ => .error s!"a model of {name} does not decode"

/-- The report of a bound question's answer: whether a step of the kind `step` can leave the bounds. -/
def boundReport (service : String) (step : LineStep) : Smt.Answer → Except String Report :=
  reportOf service step none (.unsat service step none) fun _ => .ok (.boundReached service step)

/-- A part of a response a step breaks, as its line names it. -/
def _root_.Tazuna.Smt.RespPart.text : RespPart → String
  | .opensLate => "a trigger has no deadline within its time"
  | .movesLater => "an open deadline goes or moves later without its answer"
  | .passes => "a clock line passes an open deadline"

/-- The report of a response bound question's answer: whether a step of the kind can make the response's functions
miss their slots. -/
def respBoundReport (service : String) (step : LineStep) (g : Target) : Smt.Answer → Except String Report :=
  reportOf service step (some g) (.respBound service step g false) fun _ => .ok (.respBound service step g true)

/-- The report of a response's target question (`respQuestions`): a model is a state, an input and a trigger whose step
breaks the response, recomputed in Lean (`respBreaks`). Every model breaks a part (`resp_cti`), so a model that breaks
none is an engine bug. -/
def respReport (L : Layout) (senv : ServiceEnv L v (shapes v)) (hc : v.caller.isData = true)
    (resp : ResponseV v.records v.event) (here : LineStep) (inp : SymInput v (shapes v) senv.nT) :
    Smt.Answer → Except String Report :=
  let name := here.text
  let g := Target.response resp.name
  reportOf v.name here (some g) (.unsat v.name here (some g)) fun vs =>
    let M := modelOf vs
    match (SymState.vars (v := v) 0).decode M L c.T (shapes v), inp.decode M L hc,
        decodeV L v.event (M.vars (trigVar inp)) with
    | some s, some x, some tr =>
      let tr := Ty.down _ v.event_data tr
      let r := step c.T v s x
      let after := Step.settled c.T s x
      let shown : Show (List (String × Json) × (String × Json)) := do
        let fields ← stepFields c v s x r after
        let trw ← wireOf c.T v.event tr
        pure (fields, ("trigger", trw.toJson))
      let (fields, trigger) : List (String × Json) × (String × Json) := shown.run' {}
      match respBreaks c.T resp s x tr with
      -- Unreachable while the solver answers as SMT-LIB says (`resp_cti`).
      | [] => .error s!"a model of {name} breaks no part of the response"
      | bs =>
        -- The trigger is the waiting one the second and third parts read; the first part's trigger is in `out`.
        let shownTrigger := if bs == [.opensLate] then [] else [trigger]
        .ok (.violated v.name here g (fields ++ shownTrigger ++
          [("violated", Json.arr (bs.map (Json.str ·.text)).toArray)]))
    | _, _, _ => .error s!"a model of {name} does not decode"

-- An own kind's `on_answer` is a send's, and `Content.sites` reads every send of the program.
set_option linter.tazuna.silentDefault false in
/-- An own kind's digest: SHA-256 of its request and the content of its send (`Content.sites`), so kinds of one
content have one digest wherever their sends are written. -/
def ownDigest (info : List (SiteId × Content.Info)) (key : OwnKey) : String :=
  let word := match key with
    | .command .. => "command"
    | .query .. => "query"
  let content := ((info.lookup key.answer.site).map (·.digest)).getD ""
  Sha256.hex s!"{word} {key.name.length}:{key.name} {content}".toUTF8

-- An own kind's `on_answer` is a send's, and `Content.sites` reads every send of the program.
set_option linter.tazuna.silentDefault false in
/-- An own kind's name (`OwnName`) among the service's own kinds `owns`: its label, and where kinds of other content
share the label, the abbreviated digest that tells it from them. -/
def ownName (info : List (SiteId × Content.Info)) (owns : List OwnKey) (key : OwnKey) : OwnName :=
  let kind : RequestKind := match key with
    | .command .. => .command
    | .query .. => .query
  let label (k : OwnKey) : String := ((info.lookup k.answer.site).map (·.label)).getD "(_)"
  let mine := ownDigest info key
  let others := ((owns.filter fun k => k.name == key.name && label k == label key).map (ownDigest info)).filter (· != mine)
  { kind, name := key.name, label := label key, digest := if others.isEmpty then none else some (abbrevDigest mine others) }

-- A pending shape's `on_answer` is a send's, and `Content.sites` reads every send of the program.
set_option linter.tazuna.silentDefault false in
/-- An answer shape's name: its request and requester, the literal parts of the request's payload as an own kind's label
(`ownName`), and where shapes of other content share those, the abbreviated digest of its send's content. -/
def answerName (info : List (SiteId × Content.Info)) {e : Ty} (shs : List (PendingShape e)) (k : Fin shs.length) :
    String :=
  let base (sh : PendingShape e) : String :=
    s!"answer {sh.external}.{sh.name} to {requesterText sh.requester} {((info.lookup sh.onAnswer.site).map (·.label)).getD "(_)"}"
  let dig (sh : PendingShape e) : String := ((info.lookup sh.onAnswer.site).map (·.digest)).getD ""
  let others := ((shs.filter fun o => base o == base shs[k]).map dig).filter (· != dig shs[k])
  if others.isEmpty then base shs[k] else s!"{base shs[k]} ~{abbrevDigest (dig shs[k]) others}"

def effectWire (T : List TypeDecl) {e : Ty} : EffectV e → Show Wire
  | .request r => do pure (.obj [("request", .str r.name), ("input", ← wireOf T r.input r.value)])
  | .own (.command name _ i _ value _) => do pure (.obj [("command", .str name), ("input", ← wireOf T i value)])
  | .own (.query name _ i _ value _) => do pure (.obj [("query", .str name), ("input", ← wireOf T i value)])

/-- Where one order of two own effects ends: its fault, or the state with the events it applied and the own effects it queued. -/
def orderWire (T : List TypeDecl) {v : ServiceV} : Except Fault (Acc v) → Show Json
  | .error f => pure (.mkObj [("outcome", (Outcome.fault f).json)])
  | .ok a => do
    let st ← stateWire T a.state
    let evs ← a.events.mapM (wireOf T v.event)
    let own ← a.own.mapM (effectWire T ∘ EffectV.own)
    pure (.mkObj [("outcome", Outcome.accepted.json), ("state", st.toJson), ("events", .arr (evs.map (·.toJson)).toArray),
      ("queued", .arr (own.map (·.toJson)).toArray)])

/-- What a commute line's `violated` says of the two orders `commuteOrders` reads, or the engine bug's words: every outcome a
model of the target question gives is a counterexample, and the line says which. -/
def commuteViolated (T : List TypeDecl) (a0 : Acc v) (e1 e2 : OwnEffectV v.event) : Except String (List String) :=
  let r := commuteOrders T a0 e1 e2
  match r, r.impossible with
  | _, some why => .error why
  | _, none =>
    let keptOnly := match runOwn T a0 e1 >>= (runOwn T · e2), canonOther T a0 e1 e2 with
      | .ok A, .ok C => sameDataUpToSwap a0.state.fresh a0.state.nextId A C
      | _, _ => false
    .ok (if keptOnly then
        ["steps do not commute", "the orders keep functions written at different sites or capturing different values"]
      else ["steps do not commute"])

/-- The report of a commute target's target question (`commuteQuestions`): a model is a state and two own effects whose two orders
the solver finds different, the other order run with the effects' counters as they get them in the first order and
as they get them in the other. Lean runs the orders from the model's state and compares them as the question does
(`commuteOrders`), so every model is a counterexample; where they also differ with the two effects' counters swapped, the two
do not commute (`commute_violates`). An outcome no model of the question gives is an engine bug. -/
def commuteReport (L : Layout) (k1 k2 : OwnPlace L v.event) (g : Target) (step : LineStep) :
    Smt.Answer → Except String Report :=
  reportOf v.name step (some g) (.unsat v.name step (some g)) fun vs =>
    let M := modelOf vs
    match (SymState.vars (v := v) 0).decode M L c.T (shapes v), decodeOwn L c.P v k1 (M.vars (commuteVar v)),
        decodeOwn L c.P v k2 (M.vars (commuteVar v + 1)) with
    | some s, some e1, some e2 =>
      let a0 : Acc v := { state := s }
      match commuteViolated v c.T a0 e1 e2 with
      | .error why => .error s!"a model of {step.text} {why}"
      | .ok why =>
        let shown : List (String × Json) := (do
          let st ← stateWire c.T s
          let w1 ← effectWire c.T (EffectV.own e1)
          let w2 ← effectWire c.T (EffectV.own e2)
          let o1 ← orderWire c.T (runOwn c.T a0 e1 >>= fun b => runOwn c.T b e2)
          let o2 ← orderWire c.T (canonOther c.T a0 e1 e2)
          pure [("from", Json.str "validState"), ("state", st.toJson), ("first", w1.toJson), ("second", w2.toJson),
            ("firstThenSecond", o1), ("secondThenFirst", o2)] : Show _).run' {}
        .ok (Report.violated v.name step g (shown ++ [("violated", Json.arr (why.map Json.str).toArray)]))
    -- Unreachable while the solver answers as SMT-LIB says (`commute_decode`).
    | _, _, _ => .error s!"a model of {step.text} does not decode"

/-- The line of an encoding gap of the step's questions about `g` (none: all of the step's): undecided where the
gap is the spec's, else an engine bug. -/
def gapItems (L : Layout) (step : LineStep) (g : Option Target) (r : ReportedGap) : Except String (List Item) :=
  match gapLine c.T L r with
  | .ok (k, fields) => .ok [.ready (.undecided k v.name step g fields)]
  | .error m => .error s!"service {v.name}, {step.text}: {m}"

/-- The lines of a question family with one target and two questions (a timer machine, a commute target): its
bound question and its target question where `--only` keeps the target, else the target skipped; `place` tells the
family apart where `step` may not, for the questions' names. -/
def familyItems (L : Layout) (only : Target → Option LineStep → Bool) (g : Target) (step : LineStep) (place : String)
    (built : Except ReportedGap (TypedScript × TypedScript)) (report : Smt.Answer → Except String Report)
    (targetUnsat : Bool := false) : Except String (List Item) :=
  match built with
  | .error r => gapItems c v L step (some g) r
  | .ok (bq, tq) => .ok (if only g (some step) then
      [.ask v.name none ⟨["bound", v.name, g.text, place], bq.script, boundReport v.name step⟩,
        if targetUnsat then .ready (.unsat v.name step (some g))
        else .ask v.name (some g) ⟨["target", v.name, g.text, place], tq.script, report⟩]
    else [.skipped v.name step g])

-- The bound question has no target, and its name says so.
set_option linter.tazuna.silentDefault false in
/-- Every line of the service in order: the base case, then each input kind's questions, then each commute target';
and the service's targets. -/
def serviceItems (sv : CheckedService c) (only : Target → Option LineStep → Bool) : Except String ServiceItems := do
  let v := sv.v
  let L := sv.L
  let senv := sv.senv
  let b := stateWidth v
  let mut items : List Item := []
  let mut named : List FaultTarget := []
  let mut gapKinds : List Nat := []
  let rules := ruleNamesOf v
  let info := Content.sites c.T c.program.defs
  let an := answerName info (shapes v)
  let behaviors := dedupBy (· == ·) (Tazuna.Ir.targets c.T v rules)
  let goals := behaviors.filter fun g => !g.byQuery v && only (.behavior g) none
  -- Every theorem behind a step, commute, response or dead-target line starts its induction from the initial state's
  -- invariants (`hinit`), so where the initial state breaks one only the `init` lines are printed.
  let initHolds := (Step.invariants (Step.State.init v)).isEmpty
  let mut shows : Option (List (BehaviorTarget × List (String × Thunk (Option TypedScript)))) :=
    if initHolds then some (goals.map (·, [])) else none
  for (⟨inp, hinp⟩, k) in (proveInputs v (shapes v) senv.nT b).attach.zipIdx do
    let step := LineStep.kind k (inp.text an)
    let asked := Sound.get (stepAsk L c.T c.P v senv inp) (stepAsk_ofService sv.mem c.T senv inp (proveInputs_sub hinp))
    shows := match shows, asked with
      | some acc, .ok ⟨a, _⟩ =>
        some (acc.map fun (g, qs) => (g, qs ++ [(inp.place an, Thunk.mk fun _ => showsAsk L c.T g c.P inp a)]))
      | _, _ => none
    -- Each response's questions about the kind (`respQuestions`); where the kind's questions have a gap, its line is.
    if let .ok ⟨a, _⟩ := asked then
      for ⟨resp, hr⟩ in v.responses.attach do
        let g := Target.response resp.name
        if only g (some step) then
          match Sound.get (respQuestions L senv.machines resp inp a) (respQuestions_ofService c sv.mem hr senv.machines inp a) with
          | .ok ⟨(bq, tq), _⟩ =>
            items := items ++ [.ask v.name (some g) ⟨["bound", v.name, g.text, inp.place an], bq.script,
                respBoundReport v.name step g⟩,
              .ask v.name (some g) ⟨["response", v.name, g.text, inp.place an], tq.script,
                respReport c v L senv sv.callerData resp step inp⟩]
          | .error r => items := items ++ (← gapItems c v L step (some g) r)
        else items := items ++ [.skipped v.name step g]
    match Sound.get (questions L c.T c.P v senv inp) (questions_ofService sv.mem c.T senv inp (proveInputs_sub hinp)) with
    | .error r =>
      gapKinds := gapKinds ++ [k]
      items := items ++ (← gapItems c v L step none r)
    | .ok ⟨(gs, qs), _⟩ =>
      for g in gs do
        unless named.contains g do named := named ++ [g]
      let kept := qs.filter fun q => match q.target with
        | some g => only (.fault g) (some step)
        | none => true
      -- The bound questions of every input kind decide together whether the service's lines say proved or within
      -- the bounds (`proved_sound`), so each is asked whatever `--only` keeps.
      let asked := if kept.any (·.target.isSome) then kept else kept.filter (·.target.isNone)
      -- A decided question has no model (`questions_decided`): its line is the one an unsat answer gives.
      items := items ++ asked.map (fun q =>
          if q.decided then .ready (.unsat v.name step (q.target.map .fault))
          else .ask v.name (q.target.map .fault) ⟨match q.target with
            | some g => ["target", v.name, g.text, inp.place an]
            | none => ["bound", v.name, "", inp.place an], q.script, answerReport c v L senv sv.callerData step q⟩) ++
        (qs.filterMap fun q => q.target.bind fun g => if kept.any (·.target == some g) then none else some (.fault g)).map
          (.skipped v.name step)
  let owns := L.ownsOf v.event
  let exact := Layout.exactOwns v
  let mut commutes : List Target := []
  let mut widenedAt : List (Target × List OwnName) := []
  let mut places : List (Target × Bool) := []
  -- In the order of the targets' names, which no place of a send in the source decides.
  let pairText (ks : Fin owns.length × Fin owns.length) : String :=
    (ownName info owns owns[ks.1]).text ++ " and " ++ (ownName info owns owns[ks.2]).text
  for ((k1, k2), place) in ((L.commutePlaces v.event).mergeSort (fun a b => decide (pairText a ≤ pairText b))).zipIdx do
    let key1 := owns[k1]
    let key2 := owns[k2]
    let widened := [key1, key2].filterMap fun k =>
      if exact.any (OwnKey.same k) then none else some (ownName info owns k)
    let g := Target.commute (ownName info owns key1) (ownName info owns key2)
    -- Kinds of one content share their names, so their pairs are one target.
    unless commutes.contains g do commutes := commutes ++ [g]
    unless widened.isEmpty do widenedAt := widenedAt ++ [(g, widened.eraseDups)]
    let step := LineStep.commute place ((ownName info owns key1).text ++ " and " ++ (ownName info owns key2).text)
    -- Two effects no input kind's step can have waiting together never run in either order (`CommuteOk`, `run_lines`):
    -- the target gets no target question, and no question at all where neither kind is the other's.
    let ask := L.commuteAsk c.P v senv k1 k2
    places := places ++ [(g, decide (ask = .none))]
    if ask = .none then
      items := items ++ [if only g (some step) then .ready (.unsat v.name step (some g))
        else .skipped v.name step g]
      continue
    items := items ++ (← familyItems c v L only g step s!"own {k1} {k2}"
        ((Sound.get (commuteQuestions L c.T c.P v senv k1 k2) (commuteQuestions_ofService sv.mem c.T senv k1 k2)).map (·.1))
        (commuteReport c v L k1 k2 g step) (targetUnsat := ask = .bound))
  let declared := faultTargetsOf v
  let faults := declared ++ named.filter (!declared.contains ·)
  let targets := behaviors.map .behavior ++ faults.map .fault ++ v.responses.map (.response ·.name) ++ commutes ++
    (inputPairs c.T v).map fun (a, b) => .pair a b
  let init := (initReports c v targets).map fun r => match r with
    | .unsat _ _ (some g) | .violated _ _ g _ =>
      if only g (some .init) then Item.ready r else .skipped v.name .init g
    | r => .ready r
  let fits := inputsFit L v && initFits L v
  let dead : List ShowsItem := (shows.getD []).map fun (g, asks) => { target := g, asks }
  return {
    targets
    items := init ++ if initHolds then items else []
    shows := dead
    scope := scopeBounds c.T L v sv.b (reachLits v)
    inputScope := inputBounds c.T L v sv.b (reachLits v)
    kinds := (proveInputs v (shapes v) senv.nT b).length
    gapKinds
    fits
    initHolds
    widened := widenedAt
    places
    firing := v.firingTexts }
end


def Report.service : Report → String
  | .unsat s .. | .violated s .. | .boundReached s .. | .respBound s .. | .undecided _ s .. => s

def stepOf : Report → LineStep
  | .unsat _ st _ | .violated _ st _ _ | .boundReached _ st | .respBound _ st _ _ | .undecided _ _ st _ _ => st

def targetOf : Report → Option Target
  | .unsat _ _ g | .undecided _ _ _ g _ => g
  | .violated _ _ g _ => some g
  | .boundReached .. | .respBound .. => none

/-- The line of a report, given the service's targets not proved, the bounds each of its input kinds' step can go
past (none: the bound question was unsat), every bound of the service, and the responses a bound question of which
did not read unsat. A bound question prints no line of its own: it decides whether its kind's target lines say proved
or within the bounds, and a response's whether its lines do. A commute line says within every bound of the service:
`run_lines` holds where every order of the cascade stays within the bounds, which no question proves. -/
def lineOf (spec : SpecV) (m : RunModel) (unproved : List Target) (past : LineStep → Option (List Json)) (whole : List Json)
    (respLeft : Target → Bool) (widened : List (Target × List OwnName)) (firing : List String) :
    Report → Option (Kind × List (String × Json))
  | .unsat s .init (some g) =>
    some (.prove .notViolated, [("service", Json.str s), targetField spec s g, ("step", Json.str LineStep.init.text),
      assumes .init g])
  | .unsat s step (some g) =>
    let common := [("service", Json.str s), targetField spec s g, ("step", Json.str step.text), assumes step g] ++
      widenedField g
    let bounds := match g with
      | .commute .. => some whole
      | .response _ => if respLeft g then some whole else past step
      | _ => past step
    some <| match bounds with
      | none => (.prove .proved, common)
      | some bs => (.prove .withinBounds, common ++ [m.field [("bounds", Json.arr bs.toArray)]])
  | .unsat _ _ none | .boundReached .. | .respBound .. => none
  | .violated s step g fields =>
    -- The initial state is the one state known to be reached; any other is a counterexample to induction.
    let kind : ProveKind := match step with
      | .init => .violated
      | _ => .unproved
    some (.prove kind, [("service", Json.str s), targetField spec s g, ("step", Json.str step.text)] ++ fields ++
      [assumes step g] ++ widenedField g)
  | .undecided k s step g fields =>
    some (k, m.undecided k ([("service", Json.str s)] ++ (g.map (targetField spec s)).toList ++
      [("step", Json.str step.text)] ++ fields ++ g.toList.flatMap widenedField))
where
  /-- A commute line's own kinds that stand for any handle or site of their type, where it has any. -/
  widenedField (g : Target) : List (String × Json) :=
    (widened.find? (·.1 == g)).toList.map fun (_, ws) => ("widened", Json.arr (ws.map (·.json)).toArray)
  /-- What a line's question assumes: for a step's, valid inputs (`Step.Assumption.validInputs`), which keep every
  name of a state below its counter as the question's state has them (`fault_sound`), the machines' firing bounds,
  which the step keeps, and the invariants on the state before the step; for the initial state's, nothing, as Lean
  evaluates the rule there; for a commute line's, valid inputs, which `run_lines` rests on, and no invariant. -/
  assumes (step : LineStep) (g : Target) : String × Json :=
    let held : List String := match g, step with
      | .commute .., _ => [Step.Assumption.validInputs.text]
      | .response _, _ => [Step.Assumption.validInputs.text] ++ firing ++
        nameSet ((unproved.filter (·.isInvariant)).map (·.text))
      | _, .init => []
      | _, _ => [Step.Assumption.validInputs.text] ++ firing ++
        nameSet (((unproved.filter fun g' => g'.isInvariant && g' != g)).map (·.text))
    ("assumes", Json.arr (held.map Json.str).toArray)

/-- A line of the report once its question is a job: known at once, left out by `--only`, or the answer its own job
writes. -/
inductive Placed where
  | ready (r : Report)
  | skipped (service : String) (step : LineStep) (target : Target)
  /-- The question's service and target (none: a bound question), for a run cut off before it was answered. -/
  | asked (service : String) (target : Option Target) (result : IO.Ref (Option (Except String Report)))

def Placed.service : Placed → String
  | .ready r => r.service
  | .skipped s _ _ | .asked s _ _ => s

/-- What prove's lines leave of a target to explore and search. -/
inductive Leaves where
  /-- Its lines end it: proved, violated by the initial state, or unreachable. -/
  | settled
  /-- It holds, or no step shows it, within the bounds: explore looks past them, and search, whose runs stay within
  them, has nothing to add. -/
  | pastSlots
  /-- A step from a state of the right shape breaks it or may show it, a question about it has no answer, the
  initial state breaks another invariant so prove printed no step line, or prove asks nothing about it: explore, then
  search where search encodes it. -/
  | open
deriving DecidableEq

/-- The stage whose line ends a target: prove's, explore's, or explore's where it finds a run and else search's. -/
inductive Route where
  | prove
  | explore
  | search
deriving DecidableEq

/-- Which stage ends a target, by its kind and what prove's lines leave of it. A pair of input kinds is explore's alone,
search encodes no response and no commute target, and search's runs stay within the bounds, so a target that holds
within them goes to explore alone. -/
def Target.route : Target → Leaves → Route
  | .pair .., _ => .explore
  | _, .settled => .prove
  | .response _, _ | .commute .., _ => .explore
  | _, .pastSlots => .explore
  | .fault _, .open | .behavior _, .open => .search

/-- What prove's lines say of one target: what they leave of it, and the kind of the verdict they give it where they
judge it. -/
structure Proved where
  target : Target
  leaves : Leaves
  verdict : Option Kind

/-- What the prove stage gives the later stages of a run. -/
structure Proven where
  /-- Each service whose lines prove printed, with each of its targets. -/
  services : List (String × List Proved)
  /-- The services a question the deadline cut off kept from printing. -/
  cut : List String
  /-- The targets of those services that prove would have judged. -/
  unfinished : List (String × Target)
  /-- What the direct keys of the run's questions are built from, and the answer cache, which search shares. -/
  inputs : List String
  cache : System.FilePath

/-- What a report says of its question: no model, a model, or no answer. -/
def Report.status : Report → Status
  | .unsat .. => .unsat
  | .violated .. | .boundReached .. => .sat
  | .respBound _ _ _ reached => if reached then .sat else .unsat
  | .undecided .. => .undecided

/-- The prove stage: its lines, and what they leave of each target. A run whose `--only` keeps no question and no
target the run's stages judge (a pair of input kinds only where `explores`) stops before asking anything, since its
lines would judge nothing. -/
def proveStage (cm : CheckedModel) (name : String) (opts : Options) (runStop : RunStop) (tally : IO.Ref Tally)
    (explores : Bool) : CliM (Option Proven) := do
  let c := cm.checked
  let model := cm.model
  let rm : RunModel := ⟨name, model⟩
  let solver := { (← Solver.find) with resourceLimit := model.resourceLimitNat, tally := some tally }.within runStop
  -- The engine's own digest names this build in the direct keys; it is read while the questions are built.
  let engine ← IO.asTask (prio := .dedicated) do return Sha256.hex (← IO.FS.readBinFile (← IO.appPath))
  let z3 ← IO.asTask (prio := .dedicated) solver.digest
  let mut scopes : List (String × ServiceItems) := []
  for sv in cm.services do
    match serviceItems c sv (opts.keeps sv.v.name) with
    | .ok r => scopes := scopes ++ [(sv.v.name, r)]
    | .error m => return ← stop m
  if let some kept := opts.only then
    let asks : Item → Bool
      | .ready r => (targetOf r).isSome
      | .ask _ g _ => g.isSome
      | .skipped .. => false
    let judged (s : String) (t : Target) : Bool := match t with
      | .pair .. => explores && opts.keeps s t none
      | _ => opts.keeps s t none
    unless scopes.any fun (s, sc) => !sc.shows.isEmpty || sc.items.any asks || sc.targets.any (judged s) do
      let names := scopes.flatMap fun (s, sc) =>
        (sc.targets.filter fun t => match t with | .pair .. => false | _ => true).map fun t => lineKey s t none
      let such := match names with
        | n :: _ => s!", such as {n}"
        | [] => ""
      printLine (.usage .arguments) [("message", Json.str s!"--only {kept} keeps no target, so the run would judge \
        nothing: a target reads as <service>/<target>{such}")]
      return none
  let cache := opts.cache / (← IO.ofExcept (← IO.wait z3))
  -- What builds every question's script, for the direct keys: the engine and the program it loaded, from which it
  -- computes everything else a script holds, the solver's header included.
  let inputs := [← IO.ofExcept (← IO.wait engine), Sha256.hex c.program.canonical.toUTF8]
  let mut names : Std.HashSet (List String) := {}
  let mut questions : Array Job := #[]
  let mut placed : Array Placed := #[]
  let mut deads : Array (String × BehaviorTarget × IO.Ref (Option (Except String Bool))) := #[]
  for (s, sc) in scopes do
    for it in sc.shows do
      let mut asks := []
      for (step, q) in it.asks do
        let name := ["shows", s, it.target.text, step]
        if names.contains name then return ← stop s!"two questions are named {name}"
        names := names.insert name
        asks := asks ++ [(name, q)]
      let (j, r) ← Job.of (allUnsat solver cache inputs asks)
      questions := questions.push j
      deads := deads.push (s, it.target, r)
  for (_, sc) in scopes do
    for it in sc.items do
      match it with
      | .ready r => placed := placed.push (.ready r)
      | .skipped s st g => placed := placed.push (.skipped s st g)
      | .ask s g o =>
        if names.contains o.name then return ← stop s!"two questions are named {o.name}"
        names := names.insert o.name
        let (j, r) ← Job.of do pure ((← solver.ask cache (directKey inputs o.name) o.script) >>= o.read)
        questions := questions.push j
        placed := placed.push (.asked s g r)
  runAll solver opts.jobs questions
  -- A line reads every question of its service (the bound questions and which targets are proved), so a service
  -- with a question the run's deadline cut off prints none, and its targets are listed as unfinished.
  let stopped? ← solver.stopped
  let mut cut : List String := []
  for p in placed do
    if let .asked s _ r := p then
      if (← r.get).isNone && stopped? && !cut.contains s then cut := cut ++ [s]
  for (s, _, r) in deads do
    if (← r.get).isNone && stopped? && !cut.contains s then cut := cut ++ [s]
  let mut reports : List Report := []
  let mut skipped : List (String × LineStep × Target) := []
  for p in placed do
    if cut.contains p.service then continue
    match p with
    | .ready r => reports := reports ++ [r]
    | .skipped s st g => skipped := skipped ++ [(s, st, g)]
    | .asked _ _ r =>
      match ← r.get with
      | some (.ok r) => reports := reports ++ [r]
      | some (.error m) => return ← stop m
      | none => return ← stop "a question's job never ran"
  if let some (s, step) := reports.findSome? (fun r => match r with
      | .boundReached s step | .respBound s step _ true =>
        if (scopes.find? (·.1 == s)).any (·.2.scope.isEmpty) then some (s, step) else none
      | _ => none) then
    return ← stop s!"service {s}, {step.text}: a step left the bounds of a layout with no collection"
  let mut judged : List (String × ServiceItems × List Proved × (Bool → Option (List Json)) × Bool) := []
  for (s, sc) in scopes do
    if cut.contains s then continue
    let rs := reports.filter (·.service == s)
    let skips := (skipped.filter (·.1 == s)).map (·.2)
    -- A bound question with no verdict leaves its kind's lines within the bounds too.
    let left (at? : LineStep → Bool) : Bool := rs.any fun
      | .boundReached _ st | .undecided _ _ st none _ => at? st && st.index?.isSome
      | _ => false
    -- A line rests on the states runs reach. They stay within the bounds only where no input kind's step leaves them,
    -- every input fits and the initial state does (`run_within`); the initial state's line rests on no input.
    let reach (here : Bool) : Option (List Json) := runScope (here || left fun _ => true) sc.fits sc.scope sc.inputScope
    let past (step : LineStep) : Option (List Json) := match step with
      | .init => none
      | .kind k _ => reach (left (·.index? == some k))
      | .commute .. => reach false
    let kindStatus (k : Nat) : Option KindStatus :=
      if sc.gapKinds.contains k then none
      else
        let here (st : LineStep) := st.index? == some k
        let bound := match rs.find? (fun r => match r with
            | .unsat _ st none | .boundReached _ st | .undecided _ _ st none _ => here st
            | _ => false) with
          | some r => r.status
          | none => .skipped
        let about := (rs.filterMap fun r => match targetOf r with
            | some (.fault g) => match r with
              | .unsat _ st _ | .violated _ st _ _ | .undecided _ _ st _ _ => if here st then some (g, r.status) else none
              | .boundReached .. | .respBound .. => none
            | _ => none) ++
          skips.filterMap fun (st, t) => match t with
            | .fault g => if here st then some (g, .skipped) else none
            | _ => none
        some { bound, about }
    let statuses := (List.range sc.kinds).map kindStatus
    -- A kind's bound question or encoding gap with no answer leaves every verdict that reads it undecided.
    let boundOpen := rs.any fun
      | .undecided _ _ st none _ => st.index?.isSome
      | _ => false
    let firstUndecided (about : Option Target → Bool) : Option Kind := rs.findSome? fun
      | .undecided k _ st t _ => if about t || (t.isNone && st.index?.isSome) then some k else none
      | _ => none
    let lines (t : Target) := rs.filter (targetOf · == some t)
    -- A response bound question with a model or no answer leaves the response's lines within the bounds.
    let respLeft (t : Target) : Bool := rs.any fun
      | .respBound _ _ t' reached => reached && t' == t
      | .undecided _ _ _ (some t') _ => t' == t
      | _ => false
    -- Each input kind's statuses about the response `t` (`responseVerdict`); an encoding gap is no answer. Each
    -- question gives one line, so a question with no line of its own kind is the one an undecided line answers.
    let respStatus (t : Target) (k : Nat) : RespStatus :=
      let here (r : Report) := (stepOf r).index? == some k
      let about (r : Report) : Option Status := match r with
        | .respBound _ _ t' _ | .unsat _ _ (some t') | .violated _ _ t' _ | .undecided _ _ _ (some t') _ =>
          if here r && t' == t then some r.status else none
        | _ => none
      let undecided := rs.any (about · == some .undecided)
      let statusOf (r? : Option Report) : Status := match r? with
        | some r => r.status
        | none => if undecided then .undecided else .skipped
      if sc.gapKinds.contains k then ⟨.undecided, .undecided⟩
      else if skips.any fun (st, t') => t' == t && st.index? == some k then ⟨.skipped, .skipped⟩
      else
        ⟨statusOf (rs.find? fun r => (about r).isSome && r matches .respBound ..),
          statusOf (rs.find? fun r => (about r).isSome && (r matches .unsat .. || r matches .violated ..))⟩
    -- Each commute place's statuses, by the index its lines carry (`commuteVerdict`).
    let pairStatus (k : Nat) (unasked : Bool) : PairStatus :=
      let here (st : LineStep) := match st with
        | .commute k' _ => k' == k
        | _ => false
      -- A place with no line of the question is one `--only` left out.
      let statusOf (about : Report → Bool) : Status := match rs.find? fun r => about r && here (stepOf r) with
        | some r => r.status
        | none => .skipped
      if unasked then .unasked
      else .asked (statusOf (targetOf · |>.isNone)) (statusOf (targetOf · |>.isSome))
    let pairs := sc.places.zipIdx.map fun ((t, unasked), k) => (t, pairStatus k unasked)
    let verdict (t : Target) : Leaves × Option Kind :=
      match t with
      | .fault g =>
        if (lines t).any fun | .violated _ .init _ _ => true | _ => false then (.settled, some (.prove .violated))
        else if !sc.initHolds then (.open, none)
        else match faultVerdict g sc.fits statuses with
          | .proved => (.settled, some (.prove .proved))
          | .withinBounds => (.pastSlots, some (.prove .withinBounds))
          | .unproved => (.open, some (.prove .unproved))
          | .skipped => (.open, none)
          | .undecided => (.open, firstUndecided fun
              | some (.fault g') => g' == g
              | _ => false)
      | .response _ =>
        if !sc.initHolds then (.open, none)
        else match responseVerdict ((List.range sc.kinds).map (respStatus t)) sc.fits statuses with
          | .proved => (.settled, some (.prove .proved))
          | .withinBounds => (.pastSlots, some (.prove .withinBounds))
          | .unproved => (.open, some (.prove .unproved))
          | .skipped => (.open, none)
          | .undecided => (.open, firstUndecided (· == some t))
      -- No commute target is settled: no theorem yet says two kinds no step has waiting together commute past the
      -- slots, so explore looks past them for every target.
      | .commute .. =>
        if !sc.initHolds then (.open, none)
        else match commuteVerdict ((pairs.filter (·.1 == t)).map (·.2)) (pairs.map (·.2)) statuses with
          | .withinBounds => (.pastSlots, some (.prove .withinBounds))
          | .unproved => (.open, some (.prove .unproved))
          | .undecided => (.open, rs.findSome? fun
              | .undecided k _ st t' _ => match st with
                | .commute .. => some k
                | _ => if t' == some t || (t'.isNone && st.index?.isSome) then some k else none
              | _ => none)
          | .skipped | .othersUnproved => (.open, none)
      | .behavior _ | .pair .. => (.open, none)
    let proveds := sc.targets.map fun t => let (l, k) := verdict t; ({ target := t, leaves := l, verdict := k } : Proved)
    let unproved := (proveds.filter fun p => match p.verdict with
      | some (.prove .proved) | some (.prove .withinBounds) => false
      | _ => true).map (·.target)
    -- Kinds of one content share their names, so pairs of them can give one line more than once; it prints once.
    let mut printed : Std.HashSet String := {}
    for r in rs do
      if let some (kind, fields) := lineOf c.spec rm unproved past sc.scope respLeft sc.widened sc.firing r then
        let line := (Json.mkObj (("kind", Json.str kind.name) :: fields)).compress
        unless printed.contains line do
          printed := printed.insert line
          printLine kind fields
    judged := judged ++ [(s, sc, proveds, reach, boundOpen)]
  -- A dead target is a fact, not a verdict: only where every kind's question is unsat (`unshown_sound` at any depth,
  -- else `unshown_within`); a model or no answer says nothing, and stops its family's questions.
  let mut dead : List (String × BehaviorTarget × Leaves × Kind) := []
  for (s, g, r) in deads do
    if cut.contains s then continue
    let isDead ← match ← r.get with
      | some (.ok d) => pure d
      | some (.error m) => return ← stop m
      | none => return ← stop "a question's job never ran"
    let some (_, sc, _, reach, boundOpen) := judged.find? (·.1 == s)
      | return ← stop s!"service {s} has dead questions and no scope"
    -- Unknown whether the steps stay within the bounds: the target is open, as where a question of its family has a
    -- model or no answer.
    if isDead && !boundOpen then
      let fields := [("service", Json.str s), targetField c.spec s (.behavior g),
        ("assumes", Json.arr ((Step.Assumption.ofRuns.map (·.text) ++ sc.firing).map Json.str).toArray)]
      match reach false with
      | none =>
        printLine (.prove .unreachable) fields
        dead := dead ++ [(s, g, .settled, .prove .unreachable)]
      | some bs =>
        printLine (.prove .unreachableWithinBounds) (fields ++ [rm.field [("bounds", Json.arr bs.toArray)]])
        dead := dead ++ [(s, g, .pastSlots, .prove .unreachableWithinBounds)]
  let services := judged.map fun (s, _, proveds, _, _) => (s, proveds.map fun p => match p.target with
    | .behavior g => match dead.find? fun (s', g', _, _) => s' == s && g' == g with
      | some (_, _, l, k) => { p with leaves := l, verdict := some k }
      | none => p
    | _ => p)
  let unfinished := scopes.flatMap fun (s, sc) =>
    if cut.contains s then (sc.targets.filter fun t => (match t with | .pair .. => false | _ => true) &&
      opts.keeps s t none).map (s, ·)
    else []
  return some { services, cut, unfinished, inputs, cache }

/-- Prints the run's `Run.unfinished` line where its deadline or the solver's safety net left targets, with which of
the two stopped it, and ends a run that has one at once: a cut-off explore search is pure and cannot be stopped, a job
waiting on a cut-off one never ends, and the deadline's timer sleeps on. -/
def finish (spec : SpecV) (runStop : RunStop) (unfinished : List (String × Target)) : CliM Unit := do
  unless unfinished.isEmpty do
    match ← runStop.stoppedBy with
    | some cause =>
      printLine .runUnfinished [("cause", Json.str cause.name),
        ("targets", Json.arr (unfinished.eraseDups.map fun (s, t) =>
          Json.mkObj [("service", Json.str s), targetField spec s t]).toArray)]
    | none => internal "the run left targets unfinished, but nothing stopped it"
  if runStop.deadline.isSome || !unfinished.isEmpty then
    (← IO.getStdout).flush
    IO.Process.exit (← (← read).get).worst.code.toUInt8

def finalKind (later : List Kind) (proved : Option Kind) : Option Kind :=
  (later.filter judges).getLast? <|> proved <|> later.getLast?
where judges : Kind → Bool
  | .explore .inconclusive => false
  | _ => true

/-- A target a later stage printed a line about ends with a final line. -/
theorem finalKind_isSome {later : List Kind} (proved : Option Kind) (h : later ≠ []) :
    (finalKind later proved).isSome := by
  unfold finalKind
  cases (later.filter finalKind.judges).getLast? <;> cases proved <;> simp [h]

/-- `Explore.inconclusive` leaves prove's verdict the final one. -/
theorem finalKind_inconclusive {later : List Kind} {k : Kind} (h : ∀ k' ∈ later, k' = .explore .inconclusive) :
    finalKind later (some k) = some k := by
  have : later.filter finalKind.judges = [] :=
    List.filter_eq_nil_iff.mpr fun a ha => by simp [h a ha, finalKind.judges]
  simp [finalKind, this]

/-- Prints a `Target.final` line for each target a stage of the run judged or explore took (`finalKind`), `later`
holding the explore and search stages' lines in the order they printed them. A target `--only` kept only some lines
of has no prove verdict, and an unfinished one gets none. -/
def printFinals (spec : SpecV) (opts : Options) (p : Proven) (later : List (String × Target × Kind))
    (unfinished : List (String × Target)) : CliM Unit := do
  for (s, proveds) in p.services do
    for pr in proveds do
      if !opts.keeps s pr.target none || unfinished.contains (s, pr.target) then continue
      let mine := (later.filter fun (s', t, _) => s' == s && t == pr.target).map (·.2.2)
      if let some k := finalKind mine pr.verdict then
        printLine .targetFinal [("service", Json.str s), targetField spec s pr.target, ("verdict", Json.str k.name)]

structure ExploreSpent where
  states : Nat
  transitions : Nat

def printBudgets (name : String) (m : ModelV) (tally : IO.Ref Tally) (explored : Option ExploreSpent)
    (unfinished : List (String × Target)) : CliM Unit := do
  unless unfinished.isEmpty do return
  let t ← tally.get
  let undecided := (← (← read).get).undecided
  for measure in Measure.all do
    let some b := m.budgets.find? (·.measure == measure) | continue
    let spent : Option Nat := match measure with
      | .questions => some t.scripts
      | .scriptBytes => some t.bytes
      | .largestScriptBytes => some t.largest
      | .states => explored.map (·.states)
      | .transitions => explored.map (·.transitions)
      | .undecided => some undecided
    let some v := spent | continue
    printLine (if (v : Int) ≤ b.atMost then .budgetWithin else .budgetOver)
      [("model", Json.str name), ("measure", Json.str measure.name), ("value", Lean.toJson v),
        ("atMost", Lean.toJson b.atMost)]

def startRun (root path : String) (opts : Options) :
    CliM (Option (CheckedModel × String × RunStop × IO.Ref Tally)) := do
  let start ← IO.monoMsNow
  let runStop ← RunStop.new (opts.timeout.map (start + 1000 * ·))
  let tally ← IO.mkRef ({} : Tally)
  return (← loadModel root path opts.model).map fun (cm, name) => (cm, name, runStop, tally)

/-- The `prove` command: the prove stage alone. -/
def prove (root path : String) (opts : Options) : CliM Unit := do
  let some (cm, name, runStop, tally) ← startRun root path opts | return
  let some p ← proveStage cm name opts runStop tally false | return
  printBudgets name cm.model tally none p.unfinished
  printFinals cm.checked.spec opts p [] p.unfinished
  finish cm.checked.spec runStop p.unfinished

end Tazuna.Cli
