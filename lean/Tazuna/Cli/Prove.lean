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

/-- A question about one commute place: does a step of its two kinds stay within the bounds, or do the two orders
end alike. -/
inductive CommuteQuestion where
  | bounds
  | target
deriving DecidableEq

def CommuteQuestion.line : CommuteQuestion → LineQuestion
  | .bounds => .commuteBounds
  | .target => .commute

inductive LineAnswer where
  | unsat
  | model (fields : List (LineField × Json))
  | undecided (kind : UndecidedVerdict) (fields : List (LineField × Json))

/-- What one prove question came to, with where it was asked. -/
inductive Report where
  /-- The initial state keeps the service's invariant `rule`, or breaks it, with the fields that show it. -/
  | initial (service rule : String) (broken : Option (List (LineField × Json)))
  | kind (service : String) (index : Nat) (step : InputStep) (q : KindQuestion) (answer : LineAnswer)
  | commute (service : String) (place : Nat) (first second : OwnName) (q : CommuteQuestion) (answer : LineAnswer)

def Report.service : Report → String
  | .initial s .. | .kind s .. | .commute s .. => s

def Report.target? : Report → Option Target
  | .initial _ r _ => some (.fault (.invariant none r))
  | .kind _ _ _ q _ => q.target?
  | .commute _ _ a b _ _ => some (.commute a b)

def LineAnswer.status : LineAnswer → Status
  | .unsat => .unsat
  | .model _ => .sat
  | .undecided .. => .undecided

/-- The words a line's key adds after its target's: the input kind's step, or `initial`. A commute place's line adds
none, since its target's key already holds the two own kinds' words. -/
def Report.stepText? : Report → Option String
  | .initial .. => some "initial"
  | .kind _ _ step _ _ => some step.text
  | .commute .. => none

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
  /-- Each commute target with its places, each by its number and what it asks. -/
  places : List (Target × List (Nat × CommuteAsk))
  firing : List Assumed

section
variable (solver : Solver) (c : CheckedSpec) (v : ServiceV)

def initReports (targets : List Target) : List Report :=
  let s := Step.State.init v
  let broken := Step.broken (v.invariants.fn (s.records, ()))
  targets.filterMap fun g => match g with
    | .fault (.invariant none r) =>
      if broken.contains r then
        let st := (stateWire s).run' {}
        some (.initial v.name r (some [(.state, st.toJson), (.rules, rulesJson broken)]))
      else some (.initial v.name r none)
    | _ => none

def reportOf (report : LineAnswer → Report) (sat : List (Nat × Val) → Except String LineAnswer) :
    Smt.Answer → Except String Report
  | .unsat => .ok (report .unsat)
  | .sat vs => report <$> sat vs
  | .satNoLeanValue =>
    .ok (report (.undecided ⟨.unencodable, by decide⟩ [(.gap, Json.str s!"a solver model {noLeanValue}")]))
  | .solverUnknown cause => .ok (report (.undecided ⟨.unknown, by decide⟩ [(.cause, Json.str cause.name)]))
  | .failed out => .error (solverFailed out)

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
      | some _ => .ok (.model fields)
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
      -- Unreachable while the solver answers as SMT-LIB says (`resp_cti`).
      | [] => .error s!"a model of {name} breaks no part of the response"
      | bs =>
        .ok (.model (fields ++ (if bs.any (·.waiting) then [trigger] else []) ++
          [(.breaks, Json.arr (bs.map (Json.str ·.tag.name)).toArray)]))
    | _, _, _ => .error s!"a model of {name} does not decode"

def ownDigest (key : OwnKey) : String :=
  let word := match key with
    | .command .. => "command"
    | .query .. => "query"
  Sha256.hex s!"{word} {key.name.length}:{key.name} {key.answer.site.digest}".toUTF8

def ownName (owns : List OwnKey) (key : OwnKey) : OwnName :=
  let kind : RequestKind := match key with
    | .command .. => .command
    | .query .. => .query
  let label (k : OwnKey) : String := k.answer.site.label
  let mine := ownDigest key
  let others := ((owns.filter fun k => k.name == key.name && label k == label key).map ownDigest).filter (· != mine)
  { kind, name := key.name, label := label key, digest := if others.isEmpty then none else some (abbrevDigest mine others) }

def answerStep {e : Ty} (shs : List (PendingShape e)) (k : Fin shs.length) :
    InputStep :=
  let base (sh : PendingShape e) : String × String × String × String :=
    (sh.external, sh.name, requesterText sh.requester, sh.onAnswer.site.label)
  let dig (sh : PendingShape e) : String := sh.onAnswer.site.digest
  let others := ((shs.filter fun o => base o == base shs[k]).map dig).filter (· != dig shs[k])
  let (x, n, r, p) := base shs[k]
  .answer x n r p (if others.isEmpty then none else some (abbrevDigest (dig shs[k]) others))

def effectWire {e : Ty} : EffectV e → Show Wire
  | .request r => do pure (.obj [(LineField.request.toKey, .str r.name), (LineField.input.toKey, ← wireOf r.input r.value)])
  | .own (.command name _ i _ value _) => do
    pure (.obj [(LineField.command.toKey, .str name), (LineField.input.toKey, ← wireOf i value)])
  | .own (.query name _ i _ value _) => do
    pure (.obj [(LineField.query.toKey, .str name), (LineField.input.toKey, ← wireOf i value)])

def orderWire {v : ServiceV} : Except Fault (Acc v) → Show Json
  | .error f => pure (LineField.object [(.outcome, (Halt.fault f).json)])
  | .ok a => do
    let st ← stateWire a.state
    let evs ← a.events.mapM (wireOf v.event)
    let own ← a.own.mapM (effectWire ∘ EffectV.own)
    pure (LineField.object [(.outcome, Outcome.accepted.json), (.state, st.toJson),
      (.events, .arr (evs.map (·.toJson)).toArray), (.queued, .arr (own.map (·.toJson)).toArray)])

def commuteDiff (a0 : Acc v) (e1 e2 : OwnEffectV v.event) : CommuteDiff :=
  match runOwn a0 e1 >>= (runOwn · e2), canonOther a0 e1 e2 with
  | .ok A, .ok C => if sameDataUpToSwap a0.state.fresh a0.state.nextId A C then .keptFunctions else .data
  | _, _ => .data

def commuteReport (L : Layout) (k1 k2 : OwnPlace L v.event) (place : Nat) (a b : OwnName) :
    Smt.Answer → Except String Report :=
  reportOf (.commute v.name place a b .target) fun vs =>
    let M := modelOf vs
    match (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode M L, decodeOwn L c.P v k1 (M.vars (commuteVar v)),
        decodeOwn L c.P v k2 (M.vars (commuteVar v + 1)) with
    | some s, some e1, some e2 =>
      let a0 : Acc v := { state := s }
      let differs := commuteDiff v a0 e1 e2
      let shown : List (LineField × Json) := (do
        let st ← stateWire s
        let w1 ← effectWire (EffectV.own e1)
        let w2 ← effectWire (EffectV.own e2)
        let o1 ← orderWire (runOwn a0 e1 >>= fun b => runOwn b e2)
        let o2 ← orderWire (canonOther a0 e1 e2)
        pure [(.state, st.toJson), (.firstEffect, w1.toJson), (.secondEffect, w2.toJson),
          (.firstThenSecond, o1), (.secondThenFirst, o2)] : Show _).run' {}
      .ok (.model (shown ++ [(.differs, Json.str differs.ctorName)]))
    -- Unreachable while the solver answers as SMT-LIB says (`commute_decode`).
    | _, _, _ => .error s!"a model of {(Target.commute a b).key} does not decode"

def gapItems (L : Layout) (report : LineAnswer → Report) (r : Unencodable) :
    Except String (List (Item (Obligation (Except String Report)))) :=
  (gapLine c.T L r).map fun gap => [.ready (report (.undecided ⟨.unencodable, by decide⟩ [gap]))]

def serviceItems (sv : CheckedService c) (only : Target → Option String → Bool) : Except String ServiceItems := do
  let v := sv.v
  let L := sv.L
  let senv := sv.senv
  let b := stateWidth v
  let mut items : List (Item (Obligation (Except String Report))) := []
  let mut named : List FaultTarget := []
  let mut gapKinds : List Nat := []
  let rules := ruleNamesOf v
  let an := answerStep (shapes v)
  let behaviors := dedupBy (· == ·) (Tazuna.Ir.targets v rules)
  let goals := behaviors.filter fun g => !g.byQuery v && only (.behavior g) none
  let initHolds := (Step.invariants (Step.State.init v)).isEmpty
  let mut shows : List (BehaviorTarget × List (String × Thunk (Option TypedScript))) := goals.map (·, [])
  -- A dead question rests on every input kind's step, so one kind without a step asks none.
  let mut everyStep := initHolds
  for (⟨inp, hinp⟩, k) in (proveInputs v (shapes v) senv.nT b).attach.zipIdx do
    let step := inp.step an sv.source
    let asked := Sound.get (stepAsk L c.P v senv sv.coded inp) (stepAsk_ofService sv.mem senv inp
    (proveInputs_sub hinp))
    match asked with
    | .ok ⟨a, _⟩ =>
      shows := shows.map fun (g, qs) => (g, qs ++ [(inp.place an sv.source, Thunk.mk fun _ => showsAsk L g c.P inp a)])
    | .error _ => everyStep := false
    if let .ok ⟨a, _⟩ := asked then
      for ⟨resp, hr⟩ in v.responses.attach do
        let g := Target.response resp.name
        if only g (some step.text) then
          match Sound.get (respQuestions L senv resp inp a) (respQuestions_ofService c sv.mem hr senv inp a) with
          | .ok ⟨(bq, tq), _⟩ =>
            items := items ++ [.ask v.name (some g) ⟨["bound", v.name, g.key, inp.place an sv.source], bq.script,
                boundReport (.kind v.name k step (.responseBounds resp.name))⟩,
              .ask v.name (some g) ⟨["response", v.name, g.key, inp.place an sv.source], tq.script,
                respReport c v (c.checked v sv.mem) L senv sv.callerData resp k step inp⟩]
          | .error r => items := items ++ (← gapItems c L (.kind v.name k step (.response resp.name)) r)
        else items := items ++ [.skipped v.name k g]
    match Sound.get (questions L c.P v senv sv.coded inp) (questions_ofService sv.mem senv inp (proveInputs_sub hinp)) with
    | .error r =>
      gapKinds := gapKinds ++ [k]
      items := items ++ (← gapItems c L (.kind v.name k step .bounds) r)
    | .ok ⟨(gs, qs), _⟩ =>
      for g in gs do
        unless named.contains g do named := named ++ [g]
      let kept := qs.filter fun q => match q.target with
        | some g => only (.fault g) (some step.text)
        | none => true
      items := items ++ kept.map (fun q =>
          if q.goalFalse then .ready (.kind v.name k step (.ofTarget q.target) .unsat)
          else .ask v.name (q.target.map .fault) ⟨match q.target with
            | some g => ["target", v.name, (Target.fault g).key, inp.place an sv.source]
            | none => ["bound", v.name, "", inp.place an sv.source], q.script,
            answerReport c v (c.checked v sv.mem) L senv sv.callerData k step q⟩) ++
        (qs.filterMap fun q => q.target.bind fun g => if kept.any (·.target == some g) then none else some (.fault g)).map
          (.skipped v.name k)
  let owns := L.ownsOf v.event
  let exact := Layout.exactOwns v
  let nameOf (k : Fin owns.length) : OwnName := ownName owns owns[k]
  let pairText (ks : Fin owns.length × Fin owns.length) : String := ownPairKey (nameOf ks.1) (nameOf ks.2)
  let sorted := ((L.commutePlaces v.event).mergeSort (fun a b => decide (pairText a ≤ pairText b))).zipIdx
  -- Places whose two kinds have the same names are one target's: a line can tell them apart by nothing it prints.
  let groups : List (OwnName × OwnName × List ((OwnPlace L v.event × OwnPlace L v.event) × Nat)) :=
    (sorted.map fun ((k1, k2), _) => (nameOf k1, nameOf k2)).eraseDups.map fun (a, b) =>
      (a, b, sorted.filter fun ((k1, k2), _) => nameOf k1 == a && nameOf k2 == b)
  let mut commutes : List Aimed := []
  let mut widenedAt : List (Target × List OwnName) := []
  let mut places : List (Target × List (Nat × CommuteAsk)) := []
  for (a, b, ps) in groups do
    let g := Target.commute a b
    let widened := (ps.flatMap fun ((k1, k2), _) => [k1, k2].filterMap fun k =>
      if exact.any (· == owns[k]) then none else some (nameOf k)).eraseDups
    unless widened.isEmpty do widenedAt := widenedAt ++ [(g, widened)]
    commutes := commutes ++ [⟨g, ps.map fun ((k1, k2), _) => (owns[k1], owns[k2])⟩]
    let mut asks : List (Nat × CommuteAsk) := []
    for ((k1, k2), place) in ps do
      let ask := L.commuteAsk c.P v senv k1 k2
      asks := asks ++ [(place, ask)]
      let report := Report.commute v.name place a b
      unless only g none do continue
      if ask = .none then
        items := items ++ [.ready (report .target .unsat)]
        continue
      let name (word : String) : List String := [word, v.name, g.key, s!"own {k1} {k2}"]
      match (Sound.get (commuteQuestions L c.P v senv sv.coded k1 k2) (commuteQuestions_ofService sv.mem senv k1 k2)).map
          (·.1) with
      | .error r => items := items ++ (← gapItems c L (report .target) r)
      | .ok (bq, tq) =>
        items := items ++ [.ask v.name (some g) ⟨name "bound", bq.script, boundReport (report .bounds)⟩,
          if ask = .bound then .ready (report .target .unsat)
          else .ask v.name (some g) ⟨name "target", tq.script, commuteReport c v L k1 k2 place a b⟩]
    places := places ++ [(g, asks)]
  let declared := faultTargetsOf v
  let faults := declared ++ named.filter (!declared.contains ·)
  let targets : List Aimed := behaviors.map (⟨.behavior ·, ()⟩) ++ faults.map (⟨.fault ·, ()⟩) ++
    v.responses.zipIdx.map (fun (r, j) => ⟨.response r.name, j⟩) ++ commutes ++
    (inputPairs v).map fun (a, b) => ⟨.pair a b, ()⟩
  let init := (initReports v (targets.map (·.target))).filter fun r => r.target?.all (only · (some "initial"))
  let fits := inputsFit L v && initFits L v
  let dead : List ShowsItem := if everyStep then shows.map fun (g, asks) => { target := g, asks } else []
  return {
    targets
    items := init.map .ready ++ if initHolds then items else []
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


def widenedField (widened : List (Target × List OwnName)) : Target → List (LineField × Json)
  | g@(.commute ..) => [(.widened, Json.arr (((widened.find? (·.1 == g)).toList.flatMap (·.2)).map (·.json)).toArray)]
  | _ => []

/-- A commute target's `Prove.withinBounds` line, where `commuteVerdict` over every place reads `withinBounds`. -/
def commuteLine (spec : SpecV) (m : RunModel) (s : String) (g : Target) (whole : List (LineField × Json))
    (widened : List (Target × List OwnName)) : List (LineField × Json) :=
  (.service, Json.str s) :: targetFields spec s g ++ [assumesField (Step.Assumption.ofSteps.map .run)] ++
    widenedField widened g ++ [m.field whole]

def lineOf (spec : SpecV) (m : RunModel) (unproved : List Target) (past : Nat → Option (List (LineField × Json)))
    (whole : List (LineField × Json))
    (respLeft : String → Bool) (widened : List (Target × List OwnName)) (firing : List Assumed) (r : Report) :
    Option (Kind × List (LineField × Json)) :=
  let head (g : Target) := (.service, Json.str r.service) :: aimed g
  match r with
  | .initial _ rule none => some (.prove .notViolated, head (.fault (.invariant none rule)))
  | .initial _ rule (some fields) => some (.prove .violated, head (.fault (.invariant none rule)) ++ fields)
  | .kind _ k step q answer =>
    let stepped (g : Target) := head g ++ [(.step, step.json), assumes g]
    match q, answer with
    | _, .undecided kind fields => some (undecided kind q.line q.target? ((.step, step.json) :: fields))
    | .bounds, _ | .responseBounds _, _ => none
    | .fault g, .unsat => some (bounded (past k) (stepped (.fault g)))
    | .response n, .unsat => some (bounded (if respLeft n then some whole else past k) (stepped (.response n)))
    | .fault g, .model fields => some (.prove .unproved, stepped (.fault g) ++ fields)
    | .response n, .model fields => some (.prove .unproved, stepped (.response n) ++ fields)
  | .commute _ _ a b q answer =>
    let g := Target.commute a b
    match q, answer with
    | _, .undecided kind fields => some (undecided kind q.line (some g) fields)
    -- A place's unsat target question proves nothing alone: `commuteVerdict_within` rests on every place, so the
    -- target's one line comes from `commuteLine`.
    | .bounds, _ | .target, .unsat => none
    | .target, .model fields => some (.prove .unproved, head g ++ fields ++ [assumes g] ++ widenedField widened g)
where
  aimed (g : Target) : List (LineField × Json) :=
    [targetField spec r.service g, (.only, Json.str (lineKey r.service g r.stepText?))]
  bounded : Option (List (LineField × Json)) → List (LineField × Json) → Kind × List (LineField × Json)
    | none, fields => (.prove .proved, fields)
    | some bs, fields => (.prove .withinBounds, fields ++ [m.field bs])
  undecided (k : UndecidedVerdict) (q : LineQuestion) (g? : Option Target) (fields : List (LineField × Json)) :
      Kind × List (LineField × Json) :=
    (.undecided k.1, m.undecided (.undecided k.1) ([(.service, Json.str r.service), (.stage, Json.str Stage.prove.ctorName),
      (.question, Json.str q.ctorName)] ++ g?.toList.flatMap aimed ++ fields ++ g?.toList.flatMap (widenedField widened)))
  assumes (g : Target) : LineField × Json :=
    assumesField <| match g with
      | .commute .. => Step.Assumption.ofSteps.map .run
      | .response _ => Step.Assumption.ofSteps.map .run ++ firing ++ unproved.filterMap (·.invariantTaken?)
      | _ => Step.Assumption.ofSteps.map .run ++ firing ++ (unproved.filter (· != g)).filterMap (·.invariantTaken?)

inductive Route where
  | prove
  | explore
  | search
deriving DecidableEq

/-- Whether prove's lines can settle the target: a commute target's cannot, as no theorem speaks of cascades of any
length. -/
def Target.settles : Target → Bool
  | .fault _ | .response _ => true
  | _ => false

/-- Whether prove judges the target by input kinds' or commute places' lines. -/
def Target.stepped : Target → Bool
  | .fault _ | .response _ | .commute .. => true
  | _ => false

section
/-- A target of each kind, to hold `Tazuna.Verdict.finalBasis` to the kinds prove's verdicts admit. -/
private def sampleTarget : Target.Tag → Target
  | .fault => .fault .cascade
  | .response => .response ""
  | .behavior => .behavior (.event none)
  | .commute => .commute ⟨.command, "", "", none⟩ ⟨.command, "", "", none⟩
  | .pair => .pair (.command "" none) (.command "" none)

#guard Target.Tag.all.all fun t =>
  (Tazuna.Verdict.finalBasis t (.prove ⟨.proved, by decide⟩)).isSome == (sampleTarget t).settles &&
    (Tazuna.Verdict.finalBasis t (.prove ⟨.withinBounds, by decide⟩)).isSome == (sampleTarget t).stepped
end

/-- prove's verdict on the target `t`: each kind says which targets it can be of. -/
inductive ProveVerdict (t : Target) where
  | proved (h : t.settles = true)
  | withinBounds (h : t.stepped = true)
  | violated (h : (t matches .fault _) = true)
  | unproved (h : t.stepped = true)
  | undecided (h : t.stepped = true) (k : UndecidedVerdict)
  | unreachable (h : (t matches .behavior _) = true)
  | unreachableWithinBounds (h : (t matches .behavior _) = true)

def ProveVerdict.verdict {t : Target} : ProveVerdict t → Verdict
  | .proved _ => .prove ⟨.proved, by decide⟩
  | .withinBounds _ => .prove ⟨.withinBounds, by decide⟩
  | .violated _ => .prove ⟨.violated, by decide⟩
  | .unproved _ => .prove ⟨.unproved, by decide⟩
  | .undecided _ k => .undecided k
  | .unreachable _ => .prove ⟨.unreachable, by decide⟩
  | .unreachableWithinBounds _ => .prove ⟨.unreachableWithinBounds, by decide⟩

def Target.route : (t : Target) → Option (ProveVerdict t) → Route
  | _, some (.proved _) | _, some (.violated _) | _, some (.unreachable _) => .prove
  | .fault _, some (.withinBounds _) | .behavior _, some (.unreachableWithinBounds _) => .explore
  | .fault _, _ | .behavior _, _ => .search
  | .response _, _ | .commute .., _ | .pair .., _ => .explore

structure Proved extends Aimed where
  verdict : Option (ProveVerdict target)

structure Run where
  cm : CheckedModel
  name : String
  opts : Options
  solver : Solver

def Run.rm (r : Run) : RunModel := ⟨r.name, r.cm.model⟩

structure StageOut where
  unfinished : List (String × Target)
  verdicts : List (String × Target × Verdict)

structure Proven where
  services : List (String × List Proved)
  cut : List String
  unfinished : List (String × Target)
  inputs : List String
  cache : System.FilePath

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
      | .ready r => r.target?.isSome
      | .ask _ t _ => t.isSome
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
        nothing: a key reads as <service>/<target>, as a line's only field prints it{such}")]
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
        let name := ["shows", s, (Target.behavior it.target).key, step]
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
      | .skipped s k g => placed := placed.push (.skipped s k g)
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
  let mut skipped : List (String × Nat × Target) := []
  for p in placed do
    if cut.contains p.service then continue
    match p with
    | .ready r => reports := reports ++ [r]
    | .skipped s k g => skipped := skipped ++ [(s, k, g)]
    | .ask _ _ r =>
      match ← r.get with
      | some (.ok r) => reports := reports ++ [r]
      | some (.error m) => return ← stop m
      | none => return ← stop "a question's job never ran"
  if let some (s, at_) := reports.findSome? (fun r => match r with
      | .kind s _ step .bounds (.model _) | .kind s _ step (.responseBounds _) (.model _) =>
        if (scopes.find? (·.1 == s)).any (·.2.bare) then some (s, step.text) else none
      | .commute s _ a b .bounds (.model _) =>
        if (scopes.find? (·.1 == s)).any (·.2.bare) then some (s, (Target.commute a b).key) else none
      | _ => none) then
    return ← stop s!"service {s}, {at_}: a step left the bounds of a layout with no collection"
  let mut judged : List (String × ServiceItems × List Proved × (Bool → Option (List (LineField × Json))) × Bool) := []
  for (s, sc) in scopes do
    if cut.contains s then continue
    let rs := reports.filter (·.service == s)
    let skips := (skipped.filter (·.1 == s)).map (·.2)
    let left (at? : Nat → Bool) : Bool := rs.any fun
      | .kind _ k _ .bounds (.model _) | .kind _ k _ .bounds (.undecided ..) => at? k
      | _ => false
    let reach (here : Bool) : Option (List (LineField × Json)) := runScope (here || left fun _ => true) sc.fits sc.scope
    let past (k : Nat) : Option (List (LineField × Json)) := reach (left (· == k))
    -- What the input kind `k`'s questions came to.
    let atKind (k : Nat) : List (KindQuestion × Status) := rs.filterMap fun
      | .kind _ k' _ q a => if k' == k then some (q, a.status) else none
      | _ => none
    let kindStatus (k : Nat) : Option KindStatus :=
      if sc.gapKinds.contains k then none
      else
        let bound := match (atKind k).lookup .bounds with
          | some st => st
          | none => .skipped
        let about := (atKind k).filterMap (fun (q, st) => match q with
            | .fault g => some (g, st)
            | _ => none) ++
          skips.filterMap fun (k', t) => match t with
            | .fault g => if k' == k then some (g, .skipped) else none
            | _ => none
        some { bound, about }
    let statuses := (List.range sc.kinds).map kindStatus
    let boundOpen := rs.any fun
      | .kind _ _ _ .bounds (.undecided ..) => true
      | _ => false
    let undecidedOf (r : Report) : Option UndecidedVerdict := match r with
      | .kind _ _ _ _ (.undecided k _) | .commute _ _ _ _ _ (.undecided k _) => some k
      | _ => none
    -- The first undecided kind among the target's questions and the kinds' bound questions.
    let firstUndecided (about : Report → Bool) : Option UndecidedVerdict := rs.findSome? fun r =>
      if about r || r matches .kind _ _ _ .bounds _ then undecidedOf r else none
    let respLeft (n : String) : Bool := rs.any fun
      | .kind _ _ _ (.responseBounds n') (.model _) => n' == n
      | r => r.target? == some (.response n) && (undecidedOf r).isSome
    let respStatus (n : String) (k : Nat) : RespStatus :=
      let mine := (atKind k).filter fun (q, _) => q.target? == some (.response n)
      let undecided := mine.any (·.2 == .undecided)
      let statusOf (q : KindQuestion) : Status := match mine.lookup q with
        | some st => st
        | none => if undecided then .undecided else .skipped
      if sc.gapKinds.contains k then ⟨.undecided, .undecided⟩
      else if skips.any fun (k', t) => t == .response n && k' == k then ⟨.skipped, .skipped⟩
      else ⟨statusOf (.responseBounds n), statusOf (.response n)⟩
    let pairStatus (place : Nat) (ask : CommuteAsk) : PairStatus :=
      let statusOf (q : CommuteQuestion) : Status := match rs.findSome? fun
          | .commute _ p _ _ q' a => if p == place && q' == q then some a.status else none
          | _ => none with
        | some st => st
        | none => .skipped
      if ask = .none then .unasked else .asked (statusOf .bounds) (statusOf .target)
    let pairs := sc.places.map fun (t, ps) => (t, ps.map fun (p, ask) => pairStatus p ask)
    let commutes := pairs.map fun (t, mine) => (t, commuteVerdict mine (pairs.flatMap (·.2)) statuses)
    let verdict : (t : Target) → Option (ProveVerdict t)
      | .fault g =>
        if rs.any (fun | .initial _ rule (some _) => g == .invariant none rule | _ => false) then some (.violated rfl)
        else if !sc.initHolds then none
        else match faultVerdict g sc.fits statuses with
          | .proved => some (.proved rfl)
          | .withinBounds => some (.withinBounds rfl)
          | .unproved => some (.unproved rfl)
          | .skipped => none
          | .undecided => (firstUndecided (·.target? == some (.fault g))).map (.undecided rfl)
      | .response n =>
        if !sc.initHolds then none
        else match responseVerdict ((List.range sc.kinds).map (respStatus n)) sc.fits statuses with
          | .proved => some (.proved rfl)
          | .withinBounds => some (.withinBounds rfl)
          | .unproved => some (.unproved rfl)
          | .skipped => none
          | .undecided => (firstUndecided (·.target? == some (.response n))).map (.undecided rfl)
      | .commute a b =>
        if !sc.initHolds then none
        else (commutes.lookup (.commute a b)).bind fun
          | .withinBounds => some (.withinBounds rfl)
          | .unproved => some (.unproved rfl)
          | .undecided => (firstUndecided (· matches .commute ..)).map (.undecided rfl)
          | .skipped | .othersUnproved => none
      | .behavior _ | .pair .. => none
    let proveds := sc.targets.map fun a =>
      ({ toAimed := a, verdict := verdict a.target } : Proved)
    let unproved := (proveds.filter fun p => match p.verdict with
      | some (.proved _) | some (.withinBounds _) => false
      | _ => true).map (·.target)
    for r in rs do
      if let some (kind, fields) := lineOf c.spec rm unproved past sc.scope respLeft sc.widened sc.firing r then
        printLine kind fields
    for p in proveds do
      if p.target matches .commute .. && p.verdict matches some (.withinBounds _) then
        printLine (.prove .withinBounds) (commuteLine c.spec rm s p.target sc.scope sc.widened)
    judged := judged ++ [(s, sc, proveds, reach, boundOpen)]
  -- Each dead behavior target, and whether only within the bounds.
  let mut dead : List (String × BehaviorTarget × Bool) := []
  for (s, g, r) in deads do
    if cut.contains s then continue
    let isDead ← match ← r.get with
      | some (.ok d) => pure d
      | some (.error m) => return ← stop m
      | none => return ← stop "a question's job never ran"
    let some (_, sc, _, reach, boundOpen) := judged.find? (·.1 == s)
      | return ← stop s!"service {s} has dead questions and no scope"
    if isDead && !boundOpen then
      let fields := (.service, Json.str s) :: targetFields c.spec s (.behavior g) ++ [
        assumesField (Step.Assumption.ofRuns.map .run ++ sc.firing)]
      match reach false with
      | none =>
        printLine (.prove .unreachable) fields
        dead := dead ++ [(s, g, false)]
      | some bs =>
        printLine (.prove .unreachableWithinBounds) (fields ++ [rm.field bs])
        dead := dead ++ [(s, g, true)]
  let services := judged.map fun (s, _, proveds, _, _) => (s, proveds.map fun p => match p with
    | ⟨⟨.behavior g, objects⟩, _⟩ => match dead.find? fun (s', g', _) => s' == s && g' == g with
      | some (_, _, within) =>
        ⟨⟨.behavior g, objects⟩, some (if within then .unreachableWithinBounds rfl else .unreachable rfl)⟩
      | none => p
    | p => p)
  let unfinished := scopes.flatMap fun (s, sc) =>
    if cut.contains s then
      ((sc.targets.map (·.target)).filter fun t => (match t with | .pair .. => false | _ => true) &&
        opts.keeps s t none).map (s, ·)
    else []
  return some { services, cut, unfinished, inputs, cache }

end Tazuna.Cli
