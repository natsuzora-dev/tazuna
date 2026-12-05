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

namespace Tazuna.Cli

open Lean (Json)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

def Target.invariantTaken? : Target → Option Assumed
  | .fault (.invariant m r) => some (.invariantTaken m r)
  | _ => none

abbrev Show := StateM Bind

-- A report shows a value without a wire form (an outside id whose name another id has) as null.
set_option linter.tazuna.silentDefault false in
def wireOf (T : List TypeDecl) (t : Ty) (x : t.den0) : Show Wire := do
  let ns := (← get).bind (idsOf T t x)
  set ns
  pure ((Trace.enc T ns.idName t x).getD .null)

def stateWire (T : List TypeDecl) {v : ServiceV} (s : State v) : Show Wire := do
  let records ← wireOf T v.records s.records
  let machines ← s.machines.toSigma.mapM fun ⟨m, insts⟩ => do
    let is ← insts.1.mapM fun i => do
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
    let x := v.subscriptions.get i
    pure (.obj [("event", .str x.name), ("value", ← wireOf T x.event value)])
  | .clock time none => pure (.obj [("clock", .num time)])
  | .clock time (some t) => do
    let m := v.machines.get t.machine
    pure (.obj [("clock", .num time), ("machine", .str m.name), ("key", ← wireOf T m.key t.key)])

def brokenAt {v : ServiceV} (s : State v) : FaultTarget → List String
  | .invariant none _ => broken (v.invariants.fn (s.records, ()))
  | .invariant (some name) _ => s.machines.toSigma.flatMap fun ⟨m, insts⟩ =>
    if m.name = name then insts.1.flatMap fun i => broken (m.invariants.fn (.inl (s.records, i.key, i.state, s.now, ()), ()))
    else []
  | _ => []

inductive LineStep where
  | initial
  | kind (index : Nat) (text : String)
  | commute (place : Nat) (text : String)

def LineStep.text : LineStep → String
  | .initial => "initial"
  | .kind _ t | .commute _ t => t

def lineKey (service : String) (target : Target) : Option LineStep → String
  | some step => s!"{service}/{target.text}/{step.text}"
  | none => s!"{service}/{target.text}"

def Options.keeps (o : Options) (service : String) (target : Target) (step : Option LineStep) : Bool :=
  match o.only with
  | some p => p.isPrefixOf (lineKey service target step)
  | none => true

def LineStep.index? : LineStep → Option Nat
  | .kind k _ => some k
  | _ => none

inductive LineQuestion where
  | bound
  | target (g : Target)
  | respBound (g : Target)
deriving DecidableEq

def LineQuestion.ofTarget : Option Target → LineQuestion
  | some g => .target g
  | none => .bound

def LineQuestion.target? : LineQuestion → Option Target
  | .bound => none
  | .target g | .respBound g => some g

inductive LineAnswer where
  | unsat
  | model (fields : List (LineField × Json))
  | undecided (kind : Kind) (fields : List (LineField × Json))

structure Report where
  service : String
  step : LineStep
  question : LineQuestion
  answer : LineAnswer

inductive Item (α : Type) where
  | ready (r : Report)
  | ask (service : String) (question : LineQuestion) (a : α)
  | skipped (service : String) (step : LineStep) (target : Target)

def Item.service {α : Type} : Item α → String
  | .ready r => r.service
  | .skipped s _ _ | .ask s _ _ => s

structure ShowsItem where
  target : BehaviorTarget
  asks : List (String × Thunk (Option TypedScript))

@[reducible] def Target.Objects : Target → Type
  | .response _ => Nat
  | .commute .. => List (Ir.OwnKey × Ir.OwnKey)
  | _ => Unit

structure Aimed where
  target : Target
  objects : target.Objects

structure ServiceItems where
  targets : List Aimed
  items : List (Item (Obligation (Except String Report)))
  shows : List ShowsItem
  scope : List (LineField × Json)
  bare : Bool
  kinds : Nat
  gapKinds : List Nat
  fits : Bool
  initHolds : Bool
  widened : List (Target × List OwnName)
  places : List (Target × Bool)
  firing : List Assumed

section
variable (solver : Solver) (c : CheckedSpec) (v : ServiceV)

def initReports (targets : List Target) : List Report :=
  let s := Step.State.init v
  let broken := Step.broken (v.invariants.fn (s.records, ()))
  targets.filterMap fun g => match g with
    | .fault (.invariant none r) =>
      if broken.contains r then
        let st := (stateWire c.T s).run' {}
        some ⟨v.name, .initial, .target g, .model [(.from, Json.str "initial"), (.state, st.toJson),
          (.violated, Json.arr ((nameSet broken).map Json.str).toArray)]⟩
      else some ⟨v.name, .initial, .target g, .unsat⟩
    | _ => none

def reportOf (service : String) (step : LineStep) (question : LineQuestion)
    (sat : List (Nat × Val) → Except String LineAnswer) : Smt.Answer → Except String Report
  | .unsat => .ok ⟨service, step, question, .unsat⟩
  | .sat vs => (⟨service, step, question, ·⟩) <$> sat vs
  | .satNoLeanValue => .ok ⟨service, step, question,
      .undecided (.undecided .unencodable) [(.gap, Json.str s!"a solver model {noLeanValue}")]⟩
  | .solverUnknown cause =>
    .ok ⟨service, step, question, .undecided (.undecided .unknown) [(.cause, Json.str cause.name)]⟩
  | .failed out => .error (solverFailed out)

-- A step that does not reach its end shows no state after it.
set_option linter.tazuna.silentDefault false in
def stepFields (chk : Checked c.P c.T v) (s : State v) (hinv : PendingInv c.P s) (x : Input v) :
    Show (List (LineField × Json)) := do
  let r := step c.T v s x
  let st ← stateWire c.T s
  let inp ← inputWire c.T x
  let aft ← match Step.settled c.T s x with
    | some a => do pure (← stateWire c.T a.state).toJson
    | none => pure Json.null
  let (ns, outs) := outLines c.T v (← get) x none r (step_writes chk hinv x none nofun)
  set ns
  pure [(.from, Json.str "validState"), (.state, st.toJson), (.input, inp.toJson), (.after, aft),
    (.outcome, r.outcome.json), (.out, Json.arr (outs.map (·.toWire.toJson)).toArray)]

-- A step that does not reach its invariant check shows no rules broken there.
set_option linter.tazuna.silentDefault false in
def answerReport (chk : Checked c.P c.T v) (L : Layout) (senv : ServiceEnv L v (shapes v)) (hc : v.caller.isData = true) (here : LineStep)
    (q : Question L v (shapes v) senv.nT) : Smt.Answer → Except String Report :=
  let name := here.text
  reportOf v.name here (.ofTarget (q.target.map .fault)) fun vs =>
    let M := modelOf vs
    match hS : (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode M L c.T, q.input.decode M L hc with
    | some s, some x =>
      let r := step c.T v s x
      let after := Step.settled c.T s x
      let fields : List (LineField × Json) := (stepFields c v chk s (decode_inv chk.reach hS) x).run' {}
      match q.target with
      | none => .ok (.model [])
      | some g =>
        let violated := match g, r.outcome with
          | .invariant .., _ => (after.map fun (a : Acc v) => brokenAt a.state g).getD []
          | _, .halted (.fault (.ensures _ ns)) => ns
          | _, .halted (.fault (.invalidEffect _ (.inadmissible (.rules rs)))) => rs
          | _, _ => []
        .ok (.model (fields ++ [(.violated, Json.arr ((nameSet violated).map Json.str).toArray)]))
    -- Unreachable while the solver answers as SMT-LIB says (`questions_decode`).
    | _, _ => .error s!"a model of {name} does not decode"

def boundReport (service : String) (step : LineStep) : Smt.Answer → Except String Report :=
  reportOf service step .bound fun _ => .ok (.model [])

def _root_.Tazuna.Ir.ResponseV.Part.text : ResponseV.Part → String
  | .opensLate => "a trigger has no deadline within its time"
  | .movesLater => "an open deadline goes or moves later without its answer"
  | .passes => "a clock line passes an open deadline"

def respBoundReport (service : String) (step : LineStep) (g : Target) : Smt.Answer → Except String Report :=
  reportOf service step (.respBound g) fun _ => .ok (.model [])

def respReport (chk : Checked c.P c.T v) (L : Layout) (senv : ServiceEnv L v (shapes v)) (hc : v.caller.isData = true)
    (resp : ResponseV v.records v.event) (here : LineStep) (inp : SymInput L v (shapes v) senv.nT) :
    Smt.Answer → Except String Report :=
  let name := here.text
  let g := Target.response resp.name
  reportOf v.name here (.target g) fun vs =>
    let M := modelOf vs
    match hS : (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode M L c.T, inp.decode M L hc,
        decodeV L v.event (M.vars (trigVar inp)) with
    | some s, some x, some tr =>
      let tr := Ty.down _ v.event_data tr
      let shown : Show (List (LineField × Json) × (LineField × Json)) := do
        let fields ← stepFields c v chk s (decode_inv chk.reach hS) x
        let trw ← wireOf c.T v.event tr
        pure (fields, (.trigger, trw.toJson))
      let (fields, trigger) : List (LineField × Json) × (LineField × Json) := shown.run' {}
      match resp.breaks c.T s x tr with
      -- Unreachable while the solver answers as SMT-LIB says (`resp_cti`).
      | [] => .error s!"a model of {name} breaks no part of the response"
      | bs =>
        let shownTrigger := if bs == [.opensLate] then [] else [trigger]
        .ok (.model (fields ++ shownTrigger ++
          [(.violated, Json.arr (bs.map (Json.str ·.text)).toArray)]))
    | _, _, _ => .error s!"a model of {name} does not decode"

def ownDigest (key : OwnKey) : String :=
  let word := match key with
    | .command .. => "command"
    | .query .. => "query"
  Sha256.hex s!"{word} {key.name.length}:{key.name} {key.answer.site.digest}".toUTF8

-- An own kind's `on_answer` is a send's, and `Content.sites` reads every send of the program.
set_option linter.tazuna.silentDefault false in
def ownName (info : List (SiteName × Content.Info)) (owns : List OwnKey) (key : OwnKey) : OwnName :=
  let kind : RequestKind := match key with
    | .command .. => .command
    | .query .. => .query
  let label (k : OwnKey) : String := ((info.lookup k.answer.site.toSiteName).map (·.label)).getD "(_)"
  let mine := ownDigest key
  let others := ((owns.filter fun k => k.name == key.name && label k == label key).map ownDigest).filter (· != mine)
  { kind, name := key.name, label := label key, digest := if others.isEmpty then none else some (abbrevDigest mine others) }

-- A pending shape's `on_answer` is a send's, and `Content.sites` reads every send of the program.
set_option linter.tazuna.silentDefault false in
def answerName (info : List (SiteName × Content.Info)) {e : Ty} (shs : List (PendingShape e)) (k : Fin shs.length) :
    String :=
  let base (sh : PendingShape e) : String :=
    s!"answer {sh.external}.{sh.name} to {requesterText sh.requester} {((info.lookup sh.onAnswer.site.toSiteName).map (·.label)).getD "(_)"}"
  let dig (sh : PendingShape e) : String := sh.onAnswer.site.digest
  let others := ((shs.filter fun o => base o == base shs[k]).map dig).filter (· != dig shs[k])
  if others.isEmpty then base shs[k] else s!"{base shs[k]} ~{abbrevDigest (dig shs[k]) others}"

def effectWire (T : List TypeDecl) {e : Ty} : EffectV e → Show Wire
  | .request r => do pure (.obj [(LineField.request.toKey, .str r.name), (LineField.input.toKey, ← wireOf T r.input r.value)])
  | .own (.command name _ i _ value _) => do
    pure (.obj [(LineField.command.toKey, .str name), (LineField.input.toKey, ← wireOf T i value)])
  | .own (.query name _ i _ value _) => do
    pure (.obj [(LineField.query.toKey, .str name), (LineField.input.toKey, ← wireOf T i value)])

def orderWire (T : List TypeDecl) {v : ServiceV} : Except Fault (Acc v) → Show Json
  | .error f => pure (LineField.object [(.outcome, (Halt.fault f).json)])
  | .ok a => do
    let st ← stateWire T a.state
    let evs ← a.events.mapM (wireOf T v.event)
    let own ← a.own.mapM (effectWire T ∘ EffectV.own)
    pure (LineField.object [(.outcome, Outcome.accepted.json), (.state, st.toJson),
      (.events, .arr (evs.map (·.toJson)).toArray), (.queued, .arr (own.map (·.toJson)).toArray)])

def commuteViolated (T : List TypeDecl) (a0 : Acc v) (e1 e2 : OwnEffectV v.event) : List String :=
  let keptOnly := match runOwn T a0 e1 >>= (runOwn T · e2), canonOther T a0 e1 e2 with
    | .ok A, .ok C => sameDataUpToSwap a0.state.fresh a0.state.nextId A C
    | _, _ => false
  if keptOnly then
    ["steps do not commute", "the orders keep functions written at different sites or capturing different values"]
  else ["steps do not commute"]

def commuteReport (L : Layout) (k1 k2 : OwnPlace L v.event) (g : Target) (step : LineStep) :
    Smt.Answer → Except String Report :=
  reportOf v.name step (.target g) fun vs =>
    let M := modelOf vs
    match (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode M L c.T, decodeOwn L c.P v k1 (M.vars (commuteVar v)),
        decodeOwn L c.P v k2 (M.vars (commuteVar v + 1)) with
    | some s, some e1, some e2 =>
      let a0 : Acc v := { state := s }
      let why := commuteViolated v c.T a0 e1 e2
      let shown : List (LineField × Json) := (do
        let st ← stateWire c.T s
        let w1 ← effectWire c.T (EffectV.own e1)
        let w2 ← effectWire c.T (EffectV.own e2)
        let o1 ← orderWire c.T (runOwn c.T a0 e1 >>= fun b => runOwn c.T b e2)
        let o2 ← orderWire c.T (canonOther c.T a0 e1 e2)
        pure [(.from, Json.str "validState"), (.state, st.toJson), (.firstEffect, w1.toJson), (.secondEffect, w2.toJson),
          (.firstThenSecond, o1), (.secondThenFirst, o2)] : Show _).run' {}
      .ok (.model (shown ++ [(.violated, Json.arr (why.map Json.str).toArray)]))
    -- Unreachable while the solver answers as SMT-LIB says (`commute_decode`).
    | _, _, _ => .error s!"a model of {step.text} does not decode"

def gapItems (L : Layout) (step : LineStep) (g : Option Target) (r : Unencodable) :
    List (Item (Obligation (Except String Report))) :=
  let (k, fields) := gapLine c.T L r
  [.ready ⟨v.name, step, .ofTarget g, .undecided k fields⟩]

def familyItems (L : Layout) (only : Target → Option LineStep → Bool) (g : Target) (step : LineStep) (place : String)
    (built : Except Unencodable (TypedScript × TypedScript)) (report : Smt.Answer → Except String Report)
    (targetUnsat : Bool := false) : Except String (List (Item (Obligation (Except String Report)))) :=
  match built with
  | .error r => .ok (gapItems c v L step (some g) r)
  | .ok (bq, tq) => .ok (if only g (some step) then
      [.ask v.name .bound ⟨["bound", v.name, g.text, place], bq.script, boundReport v.name step⟩,
        if targetUnsat then .ready ⟨v.name, step, .target g, .unsat⟩
        else .ask v.name (.target g) ⟨["target", v.name, g.text, place], tq.script, report⟩]
    else [.skipped v.name step g])

-- The bound question has no target, and its name says so.
set_option linter.tazuna.silentDefault false in
def serviceItems (sv : CheckedService c) (only : Target → Option LineStep → Bool) : Except String ServiceItems := do
  let v := sv.v
  let L := sv.L
  let senv := sv.senv
  let b := stateWidth v
  let mut items : List (Item (Obligation (Except String Report))) := []
  let mut named : List FaultTarget := []
  let mut gapKinds : List Nat := []
  let rules := ruleNamesOf v
  let info := Content.sites c.T c.program.defs
  let an := answerName info (shapes v)
  let behaviors := dedupBy (· == ·) (Tazuna.Ir.targets c.T v rules)
  let goals := behaviors.filter fun g => !g.byQuery v && only (.behavior g) none
  let initHolds := (Step.invariants (Step.State.init v)).isEmpty
  let mut shows : Option (List (BehaviorTarget × List (String × Thunk (Option TypedScript)))) :=
    if initHolds then some (goals.map (·, [])) else none
  for (⟨inp, hinp⟩, k) in (proveInputs v (shapes v) senv.nT b).attach.zipIdx do
    let step := LineStep.kind k (inp.text an)
    let asked := Sound.get (stepAsk L c.T c.P v senv sv.coded inp) (stepAsk_ofService sv.mem c.T senv inp
    (proveInputs_sub hinp))
    shows := match shows, asked with
      | some acc, .ok ⟨a, _⟩ =>
        some (acc.map fun (g, qs) => (g, qs ++ [(inp.place an, Thunk.mk fun _ => showsAsk L c.T g c.P inp a)]))
      | _, _ => none
    if let .ok ⟨a, _⟩ := asked then
      for ⟨resp, hr⟩ in v.responses.attach do
        let g := Target.response resp.name
        if only g (some step) then
          match Sound.get (respQuestions L senv resp inp a) (respQuestions_ofService c sv.mem hr senv inp a) with
          | .ok ⟨(bq, tq), _⟩ =>
            items := items ++ [.ask v.name (.respBound g) ⟨["bound", v.name, g.text, inp.place an], bq.script,
                respBoundReport v.name step g⟩,
              .ask v.name (.target g) ⟨["response", v.name, g.text, inp.place an], tq.script,
                respReport c v (c.checked v sv.mem) L senv sv.callerData resp step inp⟩]
          | .error r => items := items ++ gapItems c v L step (some g) r
        else items := items ++ [.skipped v.name step g]
    match Sound.get (questions L c.T c.P v senv sv.coded inp) (questions_ofService sv.mem c.T senv inp (proveInputs_sub hinp)) with
    | .error r =>
      gapKinds := gapKinds ++ [k]
      items := items ++ gapItems c v L step none r
    | .ok ⟨(gs, qs), _⟩ =>
      for g in gs do
        unless named.contains g do named := named ++ [g]
      let kept := qs.filter fun q => match q.target with
        | some g => only (.fault g) (some step)
        | none => true
      let asked := if kept.any (·.target.isSome) then kept else kept.filter (·.target.isNone)
      items := items ++ asked.map (fun q =>
          if q.decided then .ready ⟨v.name, step, .ofTarget (q.target.map .fault), .unsat⟩
          else .ask v.name (.ofTarget (q.target.map .fault)) ⟨match q.target with
            | some g => ["target", v.name, g.text, inp.place an]
            | none => ["bound", v.name, "", inp.place an], q.script, answerReport c v (c.checked v sv.mem) L senv sv.callerData step q⟩) ++
        (qs.filterMap fun q => q.target.bind fun g => if kept.any (·.target == some g) then none else some (.fault g)).map
          (.skipped v.name step)
  let owns := L.ownsOf v.event
  let exact := Layout.exactOwns v
  let mut ownPairs : List (OwnName × OwnName × Ir.OwnKey × Ir.OwnKey) := []
  let mut widenedAt : List (Target × List OwnName) := []
  let mut places : List (Target × Bool) := []
  let pairText (ks : Fin owns.length × Fin owns.length) : String :=
    (ownName info owns owns[ks.1]).text ++ " and " ++ (ownName info owns owns[ks.2]).text
  for ((k1, k2), place) in ((L.commutePlaces v.event).mergeSort (fun a b => decide (pairText a ≤ pairText b))).zipIdx do
    let key1 := owns[k1]
    let key2 := owns[k2]
    let widened := [key1, key2].filterMap fun k =>
      if exact.any (· == k) then none else some (ownName info owns k)
    let g := Target.commute (ownName info owns key1) (ownName info owns key2)
    ownPairs := ownPairs ++ [(ownName info owns key1, ownName info owns key2, key1, key2)]
    unless widened.isEmpty do widenedAt := widenedAt ++ [(g, widened.eraseDups)]
    let step := LineStep.commute place ((ownName info owns key1).text ++ " and " ++ (ownName info owns key2).text)
    let ask := L.commuteAsk c.P v senv k1 k2
    places := places ++ [(g, decide (ask = .none))]
    if ask = .none then
      items := items ++ [if only g (some step) then .ready ⟨v.name, step, .target g, .unsat⟩
        else .skipped v.name step g]
      continue
    items := items ++ (← familyItems c v L only g step s!"own {k1} {k2}"
        ((Sound.get (commuteQuestions L c.T c.P v senv sv.coded k1 k2) (commuteQuestions_ofService sv.mem c.T senv k1 k2)).map (·.1))
        (commuteReport c v L k1 k2 g step) (targetUnsat := ask = .bound))
  let commutes : List Aimed := (ownPairs.map fun (a, b, _) => (a, b)).eraseDups.map fun (a, b) =>
    ⟨.commute a b, ownPairs.filterMap fun (a', b', k) => if a' == a && b' == b then some k else none⟩
  let declared := faultTargetsOf v
  let faults := declared ++ named.filter (!declared.contains ·)
  let targets : List Aimed := behaviors.map (⟨.behavior ·, ()⟩) ++ faults.map (⟨.fault ·, ()⟩) ++
    v.responses.zipIdx.map (fun (r, j) => ⟨.response r.name, j⟩) ++ commutes ++
    (inputPairs c.T v).map fun (a, b) => ⟨.pair a b, ()⟩
  let init := (initReports c v (targets.map (·.target))).map fun r => match r.question.target? with
    | some g => if only g (some .initial) then Item.ready r else .skipped v.name .initial g
    | none => .ready r
  let fits := inputsFit L v && initFits L v
  let dead : List ShowsItem := (shows.getD []).map fun (g, asks) => { target := g, asks }
  return {
    targets
    items := init ++ if initHolds then items else []
    shows := dead
    scope := writtenFields sv.b
    bare := L.types.all fun (t, _) => match t with
      | .table .. | .bag _ | .list _ => false
      | _ => true
    kinds := (proveInputs (L := L) v (shapes v) senv.nT b).length
    gapKinds
    fits
    initHolds
    widened := widenedAt
    places
    firing := v.timerAssumptions }
end


def lineOf (spec : SpecV) (m : RunModel) (unproved : List Target) (past : LineStep → Option (List (LineField × Json)))
    (whole : List (LineField × Json))
    (respLeft : Target → Bool) (widened : List (Target × List OwnName)) (firing : List Assumed) :
    Report → Option (Kind × List (LineField × Json))
  | ⟨s, .initial, .target g, .unsat⟩ =>
    some (.prove .notViolated, [(.service, Json.str s), targetField spec s g, (.step, Json.str LineStep.initial.text),
      assumes .initial g])
  | ⟨s, step, .target g, .unsat⟩ =>
    let common := [(.service, Json.str s), targetField spec s g, (.step, Json.str step.text), assumes step g] ++
      widenedField g
    let bounds := match g with
      | .commute .. => some whole
      | .response _ => if respLeft g then some whole else past step
      | _ => past step
    some <| match bounds with
      | none => (.prove .proved, common)
      | some bs => (.prove .withinBounds, common ++ [m.field bs])
  | ⟨_, _, .bound, .unsat⟩ | ⟨_, _, .bound, .model _⟩ | ⟨_, _, .respBound _, .unsat⟩ | ⟨_, _, .respBound _, .model _⟩ =>
    none
  | ⟨s, step, .target g, .model fields⟩ =>
    let kind : ProveKind := match step with
      | .initial => .violated
      | _ => .unproved
    some (.prove kind, [(.service, Json.str s), targetField spec s g, (.step, Json.str step.text)] ++ fields ++
      [assumes step g] ++ widenedField g)
  | ⟨s, step, q, .undecided k fields⟩ =>
    some (k, m.undecided k ([(.service, Json.str s)] ++ (q.target?.map (targetField spec s)).toList ++
      [(.step, Json.str step.text)] ++ fields ++ q.target?.toList.flatMap widenedField))
where
  widenedField (g : Target) : List (LineField × Json) :=
    (widened.find? (·.1 == g)).toList.map fun (_, ws) => (.widened, Json.arr (ws.map (·.json)).toArray)
  assumes (step : LineStep) (g : Target) : LineField × Json :=
    assumesField <| match g, step with
      | .commute .., _ => Step.Assumption.ofSteps.map .run
      | .response _, _ => Step.Assumption.ofSteps.map .run ++ firing ++ unproved.filterMap (·.invariantTaken?)
      | _, .initial => []
      | _, _ => Step.Assumption.ofSteps.map .run ++ firing ++ (unproved.filter (· != g)).filterMap (·.invariantTaken?)

inductive Leaves where
  | settled
  | pastSlots
  | open
deriving DecidableEq

inductive Route where
  | prove
  | explore
  | search
deriving DecidableEq

def Target.route : Target → Leaves → Route
  | .pair .., _ => .explore
  | _, .settled => .prove
  | .response _, _ | .commute .., _ => .explore
  | _, .pastSlots => .explore
  | .fault _, .open | .behavior _, .open => .search

structure Proved extends Aimed where
  leaves : Leaves
  verdict : Option Kind

structure Run where
  cm : CheckedModel
  name : String
  opts : Options
  solver : Solver

def Run.rm (r : Run) : RunModel := ⟨r.name, r.cm.model⟩

structure StageOut where
  unfinished : List (String × Target)
  verdicts : List (String × Target × Kind)

structure Proven where
  services : List (String × List Proved)
  cut : List String
  unfinished : List (String × Target)
  inputs : List String
  cache : System.FilePath

def Report.status (r : Report) : Status :=
  match r.answer with
  | .unsat => .unsat
  | .model _ => .sat
  | .undecided .. => .undecided

def proveStage (r : Run) (explores : Bool) : CliM (Option Proven) := do
  let { cm, opts, solver, .. } := r
  let c := cm.checked
  let rm := r.rm
  let engine ← IO.asTask (prio := .dedicated) do return Sha256.hex (← IO.FS.readBinFile (← IO.appPath))
  let z3 ← IO.asTask (prio := .dedicated) solver.digest
  let mut scopes : List (String × ServiceItems) := []
  for sv in cm.services do
    match serviceItems c sv (opts.keeps sv.v.name) with
    | .ok r => scopes := scopes ++ [(sv.v.name, r)]
    | .error m => return ← stop m
  if let some kept := opts.only then
    let asks : Item (Obligation (Except String Report)) → Bool
      | .ready r => r.question.target?.isSome
      | .ask _ q _ => q.target?.isSome
      | .skipped .. => false
    let judged (s : String) (t : Target) : Bool := match t with
      | .pair .. => explores && opts.keeps s t none
      | _ => opts.keeps s t none
    unless scopes.any fun (s, sc) => !sc.shows.isEmpty || sc.items.any asks || sc.targets.any (judged s ·.target) do
      let names := scopes.flatMap fun (s, sc) =>
        ((sc.targets.map (·.target)).filter fun t => match t with | .pair .. => false | _ => true).map fun t =>
          lineKey s t none
      let such := match names with
        | n :: _ => s!", such as {n}"
        | [] => ""
      printLine (.usage .arguments) [(.message, Json.str s!"--only {kept} keeps no target, so the run would judge \
        nothing: a target reads as <service>/<target>{such}")]
      return none
  let cache := opts.cache / (← IO.ofExcept (← IO.wait z3))
  let inputs := [← IO.ofExcept (← IO.wait engine), Sha256.hex c.program.canonical.toUTF8]
  let mut names : Std.HashSet (List String) := {}
  let mut questions : Array Job := #[]
  let mut placed : Array (Item (IO.Ref (Option (Except String Report)))) := #[]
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
        let (j, r) ← Job.of do pure (o.read (← solver.ask cache (directKey inputs o.name) o.script))
        questions := questions.push j
        placed := placed.push (.ask s g r)
  runAll solver opts.jobs questions
  let stopped? ← solver.stopped
  let mut cut : List String := []
  for p in placed do
    if let .ask s _ r := p then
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
    | .ask _ _ r =>
      match ← r.get with
      | some (.ok r) => reports := reports ++ [r]
      | some (.error m) => return ← stop m
      | none => return ← stop "a question's job never ran"
  if let some (s, step) := reports.findSome? (fun r => match r with
      | ⟨s, step, .bound, .model _⟩ | ⟨s, step, .respBound _, .model _⟩ =>
        if (scopes.find? (·.1 == s)).any (·.2.bare) then some (s, step) else none
      | _ => none) then
    return ← stop s!"service {s}, {step.text}: a step left the bounds of a layout with no collection"
  let mut judged : List (String × ServiceItems × List Proved × (Bool → Option (List (LineField × Json))) × Bool) := []
  for (s, sc) in scopes do
    if cut.contains s then continue
    let rs := reports.filter (·.service == s)
    let skips := (skipped.filter (·.1 == s)).map (·.2)
    let left (at? : LineStep → Bool) : Bool := rs.any fun
      | ⟨_, st, .bound, .model _⟩ | ⟨_, st, .bound, .undecided ..⟩ => at? st && st.index?.isSome
      | _ => false
    let reach (here : Bool) : Option (List (LineField × Json)) := runScope (here || left fun _ => true) sc.fits sc.scope
    let past (step : LineStep) : Option (List (LineField × Json)) := match step with
      | .initial => none
      | .kind k _ => reach (left (·.index? == some k))
      | .commute .. => reach false
    let kindStatus (k : Nat) : Option KindStatus :=
      if sc.gapKinds.contains k then none
      else
        let here (st : LineStep) := st.index? == some k
        let bound := match rs.find? (fun r => r.question == .bound && here r.step) with
          | some r => r.status
          | none => .skipped
        let about := (rs.filterMap fun r => match r.question.target? with
            | some (.fault g) => if here r.step then some (g, r.status) else none
            | _ => none) ++
          skips.filterMap fun (st, t) => match t with
            | .fault g => if here st then some (g, .skipped) else none
            | _ => none
        some { bound, about }
    let statuses := (List.range sc.kinds).map kindStatus
    let boundOpen := rs.any fun
      | ⟨_, st, .bound, .undecided ..⟩ => st.index?.isSome
      | _ => false
    let firstUndecided (about : Option Target → Bool) : Option Kind := rs.findSome? fun
      | ⟨_, st, q, .undecided k _⟩ => if about q.target? || (q.target?.isNone && st.index?.isSome) then some k else none
      | _ => none
    let lines (t : Target) := rs.filter (·.question.target? == some t)
    let respLeft (t : Target) : Bool := rs.any fun r => match r.question, r.answer with
      | .respBound t', .model _ => t' == t
      | q, .undecided .. => q.target? == some t
      | _, _ => false
    let respStatus (t : Target) (k : Nat) : RespStatus :=
      let about (r : Report) : Option Status :=
        if r.step.index? == some k && r.question.target? == some t then some r.status else none
      let undecided := rs.any (about · == some .undecided)
      let statusOf (r? : Option Report) : Status := match r? with
        | some r => r.status
        | none => if undecided then .undecided else .skipped
      if sc.gapKinds.contains k then ⟨.undecided, .undecided⟩
      else if skips.any fun (st, t') => t' == t && st.index? == some k then ⟨.skipped, .skipped⟩
      else
        ⟨statusOf (rs.find? fun r => (about r).isSome && r.question matches .respBound _),
          statusOf (rs.find? fun r => (about r).isSome && r.question matches .target _)⟩
    let pairStatus (k : Nat) (unasked : Bool) : PairStatus :=
      let here (st : LineStep) := match st with
        | .commute k' _ => k' == k
        | _ => false
      let statusOf (about : Report → Bool) : Status := match rs.find? fun r => about r && here r.step with
        | some r => r.status
        | none => .skipped
      if unasked then .unasked
      else .asked (statusOf (·.question.target?.isNone)) (statusOf (·.question.target?.isSome))
    let pairs := sc.places.zipIdx.map fun ((t, unasked), k) => (t, pairStatus k unasked)
    let verdict (t : Target) : Leaves × Option Kind :=
      match t with
      | .fault g =>
        if (lines t).any fun r => r.step matches .initial && r.answer matches .model _ then (.settled, some (.prove .violated))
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
      | .commute .. =>
        if !sc.initHolds then (.open, none)
        else match commuteVerdict ((pairs.filter (·.1 == t)).map (·.2)) (pairs.map (·.2)) statuses with
          | .withinBounds => (.pastSlots, some (.prove .withinBounds))
          | .unproved => (.open, some (.prove .unproved))
          | .undecided => (.open, rs.findSome? fun
              | ⟨_, st, q, .undecided k _⟩ => match st with
                | .commute .. => some k
                | _ => if q.target? == some t || (q.target?.isNone && st.index?.isSome) then some k else none
              | _ => none)
          | .skipped | .othersUnproved => (.open, none)
      | .behavior _ | .pair .. => (.open, none)
    let proveds := sc.targets.map fun a =>
      let (l, k) := verdict a.target
      ({ toAimed := a, leaves := l, verdict := k } : Proved)
    let unproved := (proveds.filter fun p => match p.verdict with
      | some (.prove .proved) | some (.prove .withinBounds) => false
      | _ => true).map (·.target)
    let mut printed : Std.HashSet String := {}
    for r in rs do
      if let some (kind, fields) := lineOf c.spec rm unproved past sc.scope respLeft sc.widened sc.firing r then
        if let .ok line := kind.line fields then
          if printed.contains line then continue
          printed := printed.insert line
        printLine kind fields
    judged := judged ++ [(s, sc, proveds, reach, boundOpen)]
  let mut dead : List (String × BehaviorTarget × Leaves × Kind) := []
  for (s, g, r) in deads do
    if cut.contains s then continue
    let isDead ← match ← r.get with
      | some (.ok d) => pure d
      | some (.error m) => return ← stop m
      | none => return ← stop "a question's job never ran"
    let some (_, sc, _, reach, boundOpen) := judged.find? (·.1 == s)
      | return ← stop s!"service {s} has dead questions and no scope"
    if isDead && !boundOpen then
      let fields := [(.service, Json.str s), targetField c.spec s (.behavior g),
        assumesField (Step.Assumption.ofRuns.map .run ++ sc.firing)]
      match reach false with
      | none =>
        printLine (.prove .unreachable) fields
        dead := dead ++ [(s, g, .settled, .prove .unreachable)]
      | some bs =>
        printLine (.prove .unreachableWithinBounds) (fields ++ [rm.field bs])
        dead := dead ++ [(s, g, .pastSlots, .prove .unreachableWithinBounds)]
  let services := judged.map fun (s, _, proveds, _, _) => (s, proveds.map fun p => match p.target with
    | .behavior g => match dead.find? fun (s', g', _, _) => s' == s && g' == g with
      | some (_, _, l, k) => { p with leaves := l, verdict := some k }
      | none => p
    | _ => p)
  let unfinished := scopes.flatMap fun (s, sc) =>
    if cut.contains s then
      ((sc.targets.map (·.target)).filter fun t => (match t with | .pair .. => false | _ => true) &&
        opts.keeps s t none).map (s, ·)
    else []
  return some { services, cut, unfinished, inputs, cache }

end Tazuna.Cli
