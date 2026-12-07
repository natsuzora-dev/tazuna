import Tazuna.Cli.Run
import Tazuna.Trace.Run
import Tazuna.Smt.Prove
import Tazuna.Semantics.After
import Tazuna.Smt.ServiceLayout
import Tazuna.Semantics.CommuteOrders
import Tazuna.Smt.Commute
import Tazuna.Smt.Dead
import Tazuna.Smt.RespStepThm
import Tazuna.Ir.Content
import Tazuna.Ir.SurfaceThm
import Tazuna.Smt.CommuteVerdict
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

@[reducible] def Target.Objects : Target → Type
  | .response _ => Nat
  | .commute .. => List (Ir.OwnKey × Ir.OwnKey)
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
  widened : List (Target × List OwnName)
  firing : List Assumed
  asked : ServiceAsked sv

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
  .undecided ⟨.unencodable, by decide⟩ [(.gap, Json.str s!"a solver model {why}")]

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
      if !(commuteOrders a0 e1 e2).violated then .ok (rejectedModel "has two orders that end alike") else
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
      ask := Sound.got (stepAsk sv.L c.P sv.v sv.senv sv.coded inp)
        (stepAsk_ofService sv.mem sv.senv inp (proveInputs_sub hinp)),
      qs := Sound.got (questions sv.L c.P sv.v sv.senv sv.coded inp)
        (questions_ofService sv.mem sv.senv inp (proveInputs_sub hinp)) }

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
          qs := match ka.ask with
            | .error _ => none
            | .ok ⟨a, ha⟩ => some ((Sound.got (respQuestions sv.L sv.senv resp ka.inp a)
                (respQuestions_ofService c sv.mem hr sv.senv ka.inp a)).map fun ⟨p, hp⟩ => ⟨p, a, ha, hp⟩) },
      inputs := by rw [List.map_map]; exact hk }

/-- Each commute place's questions, ordered by the two own kinds' names. -/
def pairsOf (sv : CheckedService c) (only : Target → Option String → Bool) : List (PairAsked sv) :=
  let owns := sv.L.ownsOf sv.v.event
  let nameOf (k : Fin owns.length) : OwnName := ownName owns owns[k]
  let pairText (ks : Fin owns.length × Fin owns.length) : String := ownPairKey (nameOf ks.1) (nameOf ks.2)
  ((sv.L.commutePlaces sv.v.event).mergeSort (fun a b => decide (pairText a ≤ pairText b))).zipIdx.map
    fun (ks, place) =>
      { k1 := ks.1, k2 := ks.2, place, first := nameOf ks.1, second := nameOf ks.2,
        ask := sv.L.commuteAsk c.P sv.v sv.senv ks.1 ks.2, asks := rfl,
        keeps := only (.commute (nameOf ks.1) (nameOf ks.2)) none,
        qs := Sound.got (commuteQuestions sv.L c.P sv.v sv.senv sv.coded ks.1 ks.2)
          (commuteQuestions_ofService sv.mem sv.senv ks.1 ks.2) }

theorem mem_zipIdx_of_mem {α : Type} {l : List α} {x : α} (hx : x ∈ l) : ∃ i, (x, i) ∈ l.zipIdx := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  exact ⟨i, List.mem_iff_getElem.2 ⟨i, by simpa using hi, by simp⟩⟩

theorem pairsOf_places (sv : CheckedService c) (only : Target → Option String → Bool) :
    ∀ p ∈ sv.L.commutePlaces sv.v.event, ∃ pa ∈ pairsOf c sv only, (pa.k1, pa.k2) = p := by
  intro p hp
  unfold pairsOf
  obtain ⟨i, hi⟩ := mem_zipIdx_of_mem (List.mem_mergeSort.2 hp)
  exact ⟨_, List.mem_map_of_mem hi, rfl⟩

abbrev StepAsked (sv : CheckedService c) : Type :=
  (inp : SymInput sv.L sv.v (shapes sv.v) sv.senv.nT) × String × {a // stepAsk sv.L c.P sv.v sv.senv sv.coded inp = .ok a}

/-- Every kind's step ask, where every kind's step encodes. -/
def asksAll {sv : CheckedService c} : (kas : List (KindAsked sv)) →
    Option {xs : List (StepAsked c sv) // xs.map (·.1) = kas.map (·.inp)}
  | [] => some ⟨[], rfl⟩
  | ka :: rest => match ka.ask, asksAll rest with
    | .ok a, some ⟨xs, h⟩ => some ⟨⟨ka.inp, ka.place, a⟩ :: xs, by simp [h]⟩
    | _, _ => none

/-- Each behavior target's dead questions, none where some kind's step does not encode. -/
def showsOf (sv : CheckedService c) (only : Target → Option String → Bool) (behaviors : List BehaviorTarget)
    (kas : List (KindAsked sv))
    (hk : kas.map (·.inp) = proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v)) : List (ShowsAsked sv) :=
  match asksAll c kas with
  | none => []
  | some ⟨xs, h⟩ => behaviors.filterMap fun g =>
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
  let pairs := pairsOf c sv only
  let mut items : List (Item (Obligation (Except String Report))) := []
  for ka in kinds do
    let k := ka.index
    let step := ka.step
    if ka.ask matches .ok _ then
      for rk in resps do
        let g := Target.response rk.resp.name
        let some ra := rk.asks[k]? | throw s!"service {v.name}: response {rk.resp.name} has no questions at input kind {k}"
        if ra.keeps then
          match ra.qs with
          | some (.ok ⟨(bq, tq), _⟩) =>
            items := items ++ [.ask v.name (some g) ⟨ra.name "bound", bq.script,
                boundReport (.kind v.name k step (.responseBounds rk.resp.name))⟩,
              .ask v.name (some g) ⟨ra.name "response", tq.script,
                respReport c v (c.checked v sv.mem) L sv.senv sv.callerData rk.resp k step ra.inp⟩]
          | some (.error r) => items := items ++ (← gapItems c L (.kind v.name k step (.response rk.resp.name)) r)
          | none => pure ()
        else items := items ++ [.skipped v.name k g]
    match ka.qs with
    | .error r => items := items ++ (← gapItems c L (.kind v.name k step .bounds) r)
    | .ok ⟨(_, qs), _⟩ =>
      let kept := qs.filter fun q => match q.target with
        | some g => ka.keeps (.fault g)
        | none => true
      items := items ++ kept.map (fun q =>
          if q.goalFalse then .ready (.kind v.name k step (.ofTarget q.target) .unsat)
          else .ask v.name (q.target.map .fault) ⟨ka.name q.target, q.script,
            answerReport c v (c.checked v sv.mem) L sv.senv sv.callerData k step q⟩) ++
        (qs.filterMap fun q => q.target.bind fun g => if kept.any (·.target == some g) then none else some (.fault g)).map
          (.skipped v.name k)
  let named : List FaultTarget := kinds.foldl (fun acc ka => match ka.qs with
    | .ok ⟨(gs, _), _⟩ => gs.foldl (fun acc g => if acc.contains g then acc else acc ++ [g]) acc
    | .error _ => acc) []
  let owns := L.ownsOf v.event
  let exact := Layout.exactOwns v
  -- Places whose two kinds have the same names are one target's: a line can tell them apart by nothing it prints.
  let groups : List (OwnName × OwnName × List (PairAsked sv)) :=
    (pairs.map fun pa => (pa.first, pa.second)).eraseDups.map fun (a, b) =>
      (a, b, pairs.filter fun pa => pa.first == a && pa.second == b)
  let mut commutes : List Aimed := []
  let mut widenedAt : List (Target × List OwnName) := []
  for (a, b, ps) in groups do
    let g := Target.commute a b
    let widened := (ps.flatMap fun pa => [(pa.k1, pa.first), (pa.k2, pa.second)].filterMap fun (k, n) =>
      if exact.any (· == owns[k]) then none else some n).eraseDups
    unless widened.isEmpty do widenedAt := widenedAt ++ [(g, widened)]
    commutes := commutes ++ [⟨g, ps.map fun pa => (owns[pa.k1], owns[pa.k2])⟩]
    for pa in ps do
      let report := Report.commute v.name pa.place a b
      unless pa.keeps do continue
      if pa.ask = .none then
        items := items ++ [.ready (report .target .unsat)]
        continue
      match pa.qs with
      | .error r => items := items ++ (← gapItems c L (report .target) r)
      | .ok ⟨(bq, tq), _⟩ =>
        items := items ++ [.ask v.name (some g) ⟨pa.name "bound", bq.script, boundReport (report .bounds)⟩,
          if pa.ask = .bound then .ready (report .target .unsat)
          else .ask v.name (some g) ⟨pa.name "target", tq.script, commuteReport c v L pa.k1 pa.k2 pa.place a b⟩]
  let declared := faultTargetsOf v
  let faults := declared ++ named.filter (!declared.contains ·)
  let targets : List Aimed := behaviors.map (⟨.behavior ·, ()⟩) ++ faults.map (⟨.fault ·, ()⟩) ++
    v.responses.zipIdx.map (fun (r, j) => ⟨.response r.name, j⟩) ++ commutes ++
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
    widened := widenedAt
    firing := v.timerAssumptions
    asked :=
      { kinds, inputs := kindsOf_inputs c sv only, resps, pairs, places := pairsOf_places c sv only,
        shows := if initHolds then showsOf c sv only behaviors kinds (kindsOf_inputs c sv only) else [] } }
end

def widenedField (widened : List (Target × List OwnName)) : Target → List (LineField × Json)
  | g@(.commute ..) => [(.widened, Json.arr (((widened.find? (·.1 == g)).toList.flatMap (·.2)).map (·.json)).toArray)]
  | _ => []

/-- A commute target's `Prove.withinBounds` line, where `commuteVerdict` over every place reads `withinBounds`. -/
def commuteLine (spec : SpecV) (m : RunModel) (s : String) (g : Target) (whole : List (LineField × Json))
    (widened : List (Target × List OwnName)) : List (LineField × Json) :=
  (.service, Json.str s) :: targetFields spec s g ++ [assumesField (lineAssumes [] [] g)] ++
    widenedField widened g ++ [m.field whole]

/-- The facts the theorem of an input kind's line on a target rests on: `line_proved` or `resp_line_proved` for a
proved line, `line_within` or `resp_line_within` for one within the bounds. -/
def Answered.LineBacked (r : Answered) (inp : SymInput r.sv.L r.sv.v (shapes r.sv.v) r.sv.senv.nT) :
    KindQuestion → ProveKind → Prop
  | .fault g, .proved => r.InitHolds ∧ initFits r.sv.L r.sv.v = true ∧ inputsFit r.sv.L r.sv.v = true ∧
    (∀ i ∈ r.Kinds, BoundLine r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded False i) ∧
    FaultLine r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded g False inp
  | .fault g, .withinBounds => r.InitHolds ∧ ∀ F, F → FaultLine r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded g F inp
  | .response n, .proved => r.InitHolds ∧ initFits r.sv.L r.sv.v = true ∧ inputsFit r.sv.L r.sv.v = true ∧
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
  let ⟨hinit, h0, hin, hb, hq⟩ := h
  line_proved (r.c.checked r.sv.v r.sv.mem) (r.c.equivariant r.sv.v r.sv.mem) r.sv.senv g f hf hinit h0 hin hb inp hq is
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
  let ⟨hinit, h0, hin, hb, hm, resp, hr, hn, hq, hrb⟩ := h
  ⟨resp, hr, hn, fun is has hib =>
    resp_line_proved (r.c.checked r.sv.v r.sv.mem) (r.c.equivariant r.sv.v r.sv.mem) r.sv.senv hinit h0 hin hb inp hm hq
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
kind's step stays within the bounds and the initial state is within them, else within the bounds. -/
def faultLine (r : Answered) (hi : r.InitHolds) {ka : KindAsked r.sv} (hka : ka ∈ r.asked.kinds) (g : FaultTarget) :
    Option (KindLine r (.fault g)) :=
  if hg : ka.targetUnsat r.ans g then
    if hb : r.asked.boundsUnsat r.ans = true ∧ r.fits = true then
      some ⟨ka.inp, ka.step, .proved, fun t =>
        have hf : initFits r.sv.L r.sv.v = true ∧ inputsFit r.sv.L r.sv.v = true := by
          have := hb.2; simp only [Answered.fits, Bool.and_eq_true] at this; exact ⟨this.2, this.1⟩
        ⟨hi, hf.1, hf.2, r.asked.boundLines t hb.1 False,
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
the bounds, the initial state is within them and so does this kind's step tracking the trigger, else within them. -/
def respLine (r : Answered) (hi : r.InitHolds) {rk : RespKinds r.sv} (hrk : rk ∈ r.asked.resps)
    {ra : RespAsked rk.resp} (hra : ra ∈ rk.asks) : Option (KindLine r (.response rk.resp.name)) :=
  have hm : ra.inp ∈ r.Kinds := by
    rw [Answered.Kinds, ← rk.inputs]; exact List.mem_map_of_mem (f := (·.inp)) hra
  if ht : (ra.status r.ans).target = .unsat then
    if hb : r.asked.boundsUnsat r.ans = true ∧ r.fits = true ∧ rk.left r.ans = false ∧
        (ra.status r.ans).bound = .unsat then
      some ⟨ra.inp, ra.step, .proved, fun t =>
        have hf : initFits r.sv.L r.sv.v = true ∧ inputsFit r.sv.L r.sv.v = true := by
          have := hb.2.1; simp only [Answered.fits, Bool.and_eq_true] at this; exact ⟨this.2, this.1⟩
        have hr := RespAsked.reads (t.2.1 rk hrk ra hra)
        ⟨hi, hf.1, hf.2, r.asked.boundLines t hb.1 False, hm, rk.resp, rk.mem, rfl, hr.1 ht, hr.2 hb.2.2.2⟩⟩
    else some ⟨ra.inp, ra.step, .withinBounds, fun t =>
      ⟨hi, hm, rk.resp, rk.mem, rfl, (RespAsked.reads (t.2.1 rk hrk ra hra)).1 ht⟩⟩
  else none

def lineOf (spec : SpecV) (m : RunModel) (unproved : List Target) (r : Answered)
    (kindLine : Nat → (q : KindQuestion) → Option (KindLine r q)) (whole : List (LineField × Json))
    (widened : List (Target × List OwnName)) (firing : List Assumed) (rep : Report) :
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
  | .commute _ _ a b q answer =>
    let g := Target.commute a b
    match q, answer with
    | _, .undecided kind fields => .ok (some (undecided kind q.line (some g) fields))
    -- A place's unsat target question proves nothing alone: `commuteVerdict_within` rests on every place, so the
    -- target's one line comes from `commuteLine`.
    | .bounds, _ | .target, .unsat => .ok none
    | .target, .model fields =>
      .ok (some (.prove .unproved, head g none ++ fields ++ [assumes g] ++ widenedField widened g))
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
      g?.toList.flatMap (aimed · rep.stepText?) ++ fields ++ g?.toList.flatMap (widenedField widened)))
  assumes (g : Target) : LineField × Json := assumesField (lineAssumes firing unproved g)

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

/-- prove's verdict on the target `t`: each kind says which targets it can be of, and a verdict a theorem gives
carries what prove read and the facts that theorem rests on, given that the answers it read are Z3's. -/
inductive ProveVerdict (t : Target) where
  | proved (h : t.settles = true) (r : Answered) (backed : r.Trusted → r.Proves t)
  | withinBounds (h : t.stepped = true) (r : Answered) (backed : r.Trusted → r.ProvesWithin t)
  | violated (h : (t matches .fault _) = true)
  | unproved (h : t.stepped = true)
  | undecided (h : t.stepped = true) (k : UndecidedVerdict)
  | unreachable (h : (t matches .behavior _) = true) (r : Answered) (backed : r.Trusted → r.ShowsDead t)
  | unreachableWithinBounds (h : (t matches .behavior _) = true) (r : Answered)
    (backed : r.Trusted → r.ShowsDeadWithin t)

def ProveVerdict.verdict {t : Target} : ProveVerdict t → Verdict
  | .proved .. => .prove ⟨.proved, by decide⟩
  | .withinBounds .. => .prove ⟨.withinBounds, by decide⟩
  | .violated _ => .prove ⟨.violated, by decide⟩
  | .unproved _ => .prove ⟨.unproved, by decide⟩
  | .undecided _ k => .undecided k
  | .unreachable .. => .prove ⟨.unreachable, by decide⟩
  | .unreachableWithinBounds .. => .prove ⟨.unreachableWithinBounds, by decide⟩

def Target.route : (t : Target) → Option (ProveVerdict t) → Route
  | _, some (.proved ..) | _, some (.violated _) | _, some (.unreachable ..) => .prove
  | .fault _, some (.withinBounds ..) | .behavior _, some (.unreachableWithinBounds ..) => .explore
  | .fault _, _ | .behavior _, _ => .search
  | .response _, _ | .commute .., _ | .pair .., _ => .explore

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

structure StageOut where
  unfinished : List (String × Target)
  verdicts : List (String × Target × Verdict)

structure Proven where
  services : List (String × List Proved)
  cut : List String
  unfinished : List (String × Target)
  inputs : List String
  cache : System.FilePath

def Report.status? : Report → Option Status
  | .kind _ _ _ _ a | .commute _ _ _ _ _ a => some a.status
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
  let cache := opts.cache / (← IO.ofExcept (← IO.wait z3))
  let inputs := [← IO.ofExcept (← IO.wait engine), Sha256.hex (programKey r.ir).1.toUTF8, r.name]
  let mut names : Std.HashSet (List String) := {}
  let mut questions : Array Job := #[]
  let mut placed : Array (Item (List String × IO.Ref (Option (Except String Report)))) := #[]
  let mut deads : Array (String × BehaviorTarget × IO.Ref (Option (Except String Bool))) := #[]
  for ⟨sv, sc⟩ in scopes do
    let s := sv.v.name
    for sh in sc.asked.shows do
      let mut asks := []
      for ⟨inp, step, a⟩ in sh.asks do
        let name := ["shows", s, (Target.behavior sh.target).key, step]
        if names.contains name then return ← stop s!"two questions are named {name}"
        names := names.insert name
        asks := asks ++ [(name, Thunk.mk fun _ => showsAsk sv.L sh.target c.P inp a.1)]
      let (j, r) ← Job.of (allUnsat solver cache inputs asks)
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
  runAll solver opts.jobs questions
  let stopped? ← solver.stopped
  let mut cut : List String := []
  for p in placed do
    if let .ask s _ (_, r) := p then
      if (← r.get).isNone && stopped? && !cut.contains s then cut := cut ++ [s]
  for (s, _, r) in deads do
    if (← r.get).isNone && stopped? && !cut.contains s then cut := cut ++ [s]
  let mut reports : List Report := []
  let mut answered : Std.HashMap (List String) Report := {}
  for p in placed do
    if cut.contains p.service then continue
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
  -- Whether each dead target's questions were all unsat.
  let mut deadOf : List (String × BehaviorTarget × Bool) := []
  for (s, g, r) in deads do
    if cut.contains s then continue
    match ← r.get with
    | some (.ok d) => deadOf := deadOf ++ [(s, g, d)]
    | some (.error m) => return ← stop m
    | none => return ← stop "a question's job never ran"
  if let some (s, at_) := reports.findSome? (fun r => match r with
      | .kind s _ step .bounds (.model _) | .kind s _ step (.responseBounds _) (.model _) =>
        if (scopes.find? (·.1.v.name == s)).any (·.2.bare) then some (s, step.text) else none
      | .commute s _ a b .bounds (.model _) =>
        if (scopes.find? (·.1.v.name == s)).any (·.2.bare) then some (s, (Target.commute a b).key) else none
      | _ => none) then
    return ← stop s!"service {s}, {at_}: a step left the bounds of a layout with no collection"
  let ans (n : List String) : Option Status := (answered[n]?).bind Report.status?
  let mut judged : List (String × Answered × List Assumed × List (LineField × Json) × List Proved) := []
  for ⟨sv, sc⟩ in scopes do
    let s := sv.v.name
    if cut.contains s then continue
    let sa := sc.asked
    let ar : Answered :=
      ⟨sv, sa, ans, fun g => (deadOf.find? fun (s', g', _) => s' == s && g' == g).any (·.2.2)⟩
    let rs := reports.filter (·.service == s)
    let ks := (sa.statuses ans).map (·.2)
    let undecidedOf (r : Report) : Option UndecidedVerdict := match r with
      | .kind _ _ _ _ (.undecided k _) | .commute _ _ _ _ _ (.undecided k _) => some k
      | _ => none
    -- The first undecided kind among the target's questions and the kinds' bound questions.
    let firstUndecided (about : Report → Bool) : Option UndecidedVerdict := rs.findSome? fun r =>
      if about r || r matches .kind _ _ _ .bounds _ then undecidedOf r else none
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
          | .undecided => (firstUndecided (·.target? == some (.fault g))).map (.undecided rfl)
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
            | .undecided => (firstUndecided (·.target? == some (.response n))).map (.undecided rfl)
        | .commute a b =>
          let mine := (sa.pairs.filter fun pa => pa.first == a && pa.second == b).map (·.status ans)
          let ps := sa.pairs.map fun pa => ((pa.k1, pa.k2), pa.status ans)
          if mine.isEmpty then none
          else match h : commuteVerdict mine (ps.map (·.2)) ((sa.statuses ans).map (·.2)) with
            | .withinBounds => some (.withinBounds rfl ar fun t => ⟨hinit, mine, ps, _, sa.pairsRead t, sa.read t, h⟩)
            | .unproved => some (.unproved rfl)
            | .undecided => (firstUndecided (· matches .commute ..)).map (.undecided rfl)
            | .skipped | .othersUnproved => none
        | .behavior _ | .pair .. => none
      else none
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
    -- Two commute places whose kinds print the same names are one target's, and their counterexamples can read alike:
    -- a line already printed says nothing new.
    let mut printed : Std.HashSet String := {}
    for r in rs do
      match lineOf c.spec rm unproved ar kindLine sc.scope sc.widened sc.firing r with
      | .ok (some (kind, fields)) =>
        match kind.line fields with
        | .ok line =>
          unless printed.contains line.1.print do
            printed := printed.insert line.1.print
            printLine kind fields
        | .error _ => printLine kind fields
      | .ok none => pure ()
      | .error m => return ← stop m
    for p in proveds do
      if p.target matches .commute .. && p.verdict matches some (.withinBounds ..) then
        printLine (.prove .withinBounds) (commuteLine c.spec rm s p.target sc.scope sc.widened)
    judged := judged ++ [(s, ar, sc.firing, sc.scope, proveds)]
  -- Each dead behavior target's verdict, where its dead questions were all unsat and no bound question is open.
  let mut dead : List (String × (g : BehaviorTarget) × ProveVerdict (.behavior g)) := []
  for (s, g, _) in deadOf do
    let some (_, ar, firing, scope, _) := judged.find? (·.1 == s)
      | return ← stop s!"service {s} has dead questions and no scope"
    let some ⟨sh, hsh⟩ := ar.asked.shows.attach.find? (·.1.target == g)
      | return ← stop s!"service {s}: dead questions of {(Target.behavior g).key} that it never asked"
    let boundOpen := ar.asked.kinds.any fun ka => (ka.kindStatus ar.ans).any (·.bound == .undecided)
    if hd : ar.dead sh.target = true ∧ boundOpen = false then
      let some ⟨_, hinit⟩ := (if hi : (Step.invariants (Step.State.init ar.sv.v)).isEmpty then
          some ⟨(), List.isEmpty_iff.1 hi⟩ else none : Option {_u : Unit // ar.InitHolds})
        | return ← stop s!"service {s} asked dead questions from an initial state that breaks an invariant"
      let fields := (.service, Json.str s) :: targetFields c.spec s (.behavior sh.target) ++ [
        assumesField (deadAssumes firing)]
      if hb : ar.asked.boundsUnsat ar.ans = true ∧ ar.fits = true then
        have hf : initFits ar.sv.L ar.sv.v = true ∧ inputsFit ar.sv.L ar.sv.v = true := by
          have := hb.2; simp only [Answered.fits, Bool.and_eq_true] at this; exact ⟨this.2, this.1⟩
        printLine (.prove .unreachable) fields
        dead := dead ++ [(s, ⟨sh.target, .unreachable rfl ar fun t =>
          ⟨hinit, sh.byQuery, hf.1, hf.2, sh.showsLine (t.2.2.2 sh hsh) hd.1 (ar.asked.boundLines t hb.1 False)⟩⟩)]
      else
        printLine (.prove .unreachableWithinBounds) (fields ++ [rm.field scope])
        dead := dead ++ [(s, ⟨sh.target, .unreachableWithinBounds rfl ar fun t =>
          ⟨hinit, sh.byQuery, fun _ hF => sh.showsLine (t.2.2.2 sh hsh) hd.1 (sh.boundFits hF)⟩⟩)]
  let services := judged.map fun (s, _, _, _, proveds) => (s, proveds.map fun p => match p with
    | ⟨⟨.behavior g, objects⟩, _⟩ =>
      match dead.findSome? fun (s', ⟨g', v⟩) => if s' == s then if h : g' = g then some (h ▸ v) else none else none with
      | some v => ⟨⟨.behavior g, objects⟩, some v⟩
      | none => p
    | p => p)
  let unfinished := scopes.flatMap fun ⟨sv, sc⟩ =>
    if cut.contains sv.v.name then
      ((sc.targets.map (·.target)).filter fun t => (match t with | .pair .. => false | _ => true) &&
        opts.keeps sv.v.name t none).map (sv.v.name, ·)
    else []
  return some { services, cut, unfinished, inputs, cache }

end Tazuna.Cli
