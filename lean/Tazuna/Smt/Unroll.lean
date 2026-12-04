import Tazuna.Smt.ShownStep

/-! The unrolled run: a script whose models are runs of `d` inputs from the initial state (bounded model checking,
as CBMC and Kani unroll). The initial state is constants, so the solver folds the first step. Each step is one input
kind chosen by a selector: the chosen kind's step encoding (`encodeStep`, `step_encode`) holds from the state before, its input
carries only names the service made or names from outside (`atomsT`, `Input.Valid`), every id it carries that the
service made is one an earlier step's out lines showed (`SymInput.knownT`, `Input.Shown`), the step stays within the
slots (its condition) and takes place (neither faults nor is refused). The state after is the chosen kind's end terms,
one shared term per component, which the next step reads as its state. A script stays linear in `d` because each
component is defined once however often later steps read it, and its only constants are the selectors and the inputs,
whose values a run fixes one by one: so every taken run is a model without any argument about which constants a term
reads (`runs_covered`), and every model is a taken run (`unrollOne_at`). An answer's kinds (one per pending shape
and slot) share one selector value and are told apart by the case each asks about, so the selector's value is the
input's kind, whichever slot holds the request. A goal on the steps (what search asks) is the only part callers add,
as the last assertion (`UnrollBase.withGoal`). -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- Every kind a selector tells apart, in selector order. -/
def PickKind.all (v : ServiceV) : List (PickKind v) :=
  (List.finRange _).map .command ++ (List.finRange _).map .query ++ [.answer] ++ (List.finRange _).map .event ++
    .clock :: (List.finRange _).map .timer

/-- The symbolic inputs of a kind a step of an unrolled run can take, each with its terms from a given constant on: an
answer at each pending shape and slot where requests can wait (`answers`), a clock line that names a timer only for a
machine with one. -/
def PickKind.inputs {L : Layout} {v : ServiceV} (shs : List (PendingShape v.event)) (n : Nat) (answers : Bool) :
    PickKind v → List (Nat → SymInput L v shs n)
  | .command i => [fun b => .command i (.var b) (.var (b + 1))]
  | .query i => [fun b => .query i (.var b) (.var (b + 1))]
  | .answer => if answers then (List.finRange shs.length).flatMap fun k => (List.finRange n).map fun j =>
      fun b => .answer k j (.var b) (.var (b + 1)) else []
  | .event i => [fun b => .event i (.var b)]
  | .clock => [fun b => .clock (.var b) none]
  | .timer j => if (v.machines.get j).timers.isSome then [fun b => .clock (.var b) (some ⟨j, .var (b + 1)⟩)] else []

/-- The input kinds a step of an unrolled run can take, in selector order, each with how many constants its terms take
and its terms from a given constant on. A query writes nothing, but answers; an answer that matches no request is
refused, so it is no kind. -/
def unrollKinds {L : Layout} (v : ServiceV) (shs : List (PendingShape v.event)) (n : Nat) (answers : Bool) :
    List (Nat × (Nat → SymInput L v shs n)) :=
  (PickKind.all v).flatMap fun k => (k.inputs shs n answers).map fun f => ((f 0).tys.length, f)

/-- Which kind of `unrollKinds` a kind is, as its proofs take the kinds apart. -/
theorem mem_unrollKinds {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat} {ans : Bool}
    {p : Nat × (Nat → SymInput L v shs n)} (hp : p ∈ unrollKinds (L := L) v shs n ans) :
    ((((∃ i, i ∈ List.finRange v.commands.length ∧ (2, fun b => .command i (.var b) (.var (b + 1))) = p) ∨
          ∃ i, i ∈ List.finRange v.queries.length ∧ (2, fun b => .query i (.var b) (.var (b + 1))) = p) ∨
        p ∈ (if ans then (List.finRange shs.length).flatMap fun k => (List.finRange n).map fun j =>
          (2, fun b => .answer k j (.var b) (.var (b + 1))) else [])) ∨
        ∃ i, i ∈ List.finRange v.subscribes.length ∧ (1, fun b => .event i (.var b)) = p) ∨
      p = (1, fun b => .clock (.var b) none) ∨
        ∃ j, j ∈ v.timed ∧ (2, fun b => .clock (.var b) (some ⟨j, .var (b + 1)⟩)) = p := by
  simp only [unrollKinds, PickKind.all, List.flatMap_append, List.flatMap_map, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, PickKind.inputs,
    List.mem_ite_nil_right, List.map_cons, List.map_nil, List.not_mem_nil, or_false, List.mem_finRange, true_and] at hp
  rcases hp with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨_, ⟨ha, k, j, rfl⟩, rfl⟩) | ⟨i, rfl⟩) | (rfl | ⟨j, _, ⟨ht, rfl⟩, rfl⟩)
  · exact .inl (.inl (.inl (.inl ⟨i, List.mem_finRange _, rfl⟩)))
  · exact .inl (.inl (.inl (.inr ⟨i, List.mem_finRange _, rfl⟩)))
  · exact .inl (.inl (.inr (by simp only [ha, ite_true, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]; exact ⟨k, j, rfl⟩)))
  · exact .inl (.inr ⟨i, List.mem_finRange _, rfl⟩)
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨j, List.mem_filter.2 ⟨List.mem_finRange _, ht⟩, rfl⟩)

theorem PickKind.mem_all {v : ServiceV} (k : PickKind v) : k ∈ PickKind.all v := by
  cases k <;> simp [PickKind.all]

theorem mem_unrollKinds_of {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat} {ans : Bool}
    (k : PickKind v) {f : Nat → SymInput L v shs n} (hf : f ∈ k.inputs shs n ans) :
    ((f 0).tys.length, f) ∈ unrollKinds v shs n ans :=
  List.mem_flatMap.2 ⟨k, k.mem_all, List.mem_map_of_mem hf⟩

/-- The selector's value for the kind: its position in `PickKind.all`. -/
def PickKind.pick {v : ServiceV} (k : PickKind v) : Nat := (PickKind.all v).idxOf k

theorem PickKind.pick_lt {v : ServiceV} (k : PickKind v) : k.pick < (PickKind.all v).length :=
  List.idxOf_lt_length_of_mem k.mem_all

theorem PickKind.getElem?_pick {v : ServiceV} (k : PickKind v) : (PickKind.all v)[k.pick]? = some k := by
  rw [List.getElem?_eq_getElem k.pick_lt]
  exact congrArg some (List.getElem_idxOf k.pick_lt)

theorem PickKind.pick_inj {v : ServiceV} {a b : PickKind v} (h : a.pick = b.pick) : a = b :=
  Option.some.inj (a.getElem?_pick.symm.trans (h ▸ b.getElem?_pick))

section
variable {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat}

/-- The kinds with their terms at consecutive constants from `b` on, and the constant after the last. -/
def placeKinds : List (Nat × (Nat → SymInput L v shs n)) → Nat → List (SymInput L v shs n) × Nat
  | [], b => ([], b)
  | (w, f) :: ks, b => let (xs, e) := placeKinds ks (b + w); (f b :: xs, e)

end

/-- The terms that each component of the state is `a`'s where `c` holds and `b`'s elsewhere. -/
def SymState.ite {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} (c : Term .bool) (a b : SymState L v shs) : SymState L v shs :=
  ⟨.ite c a.records b.records, .ite c a.now b.now, .ite c a.fresh b.fresh, .ite c a.nextId b.nextId,
    .ite c a.pending b.pending, PerMachine.zipWith (fun x y => Term.ite c x y) a.machines b.machines⟩

/-- Each component of the state as one shared term, which a script defines once however often it is read. -/
def SymState.share {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} (S : SymState L v shs) : SymState L v shs :=
  ⟨S.records.share, S.now.share, S.fresh.share, S.nextId.share, S.pending.share, S.machines.map Term.share⟩

/-- The state a step's end leaves where it does not fault: what the cascade leaves, the pending table it writes, and
the time `now`. -/
def FinishOut.state {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} (fo : FinishOut L v shs) (now : Term .int) : SymState L v shs :=
  ⟨fo.settle.terms.done.records, now, fo.settle.terms.fresh, fo.settle.terms.done.nextId, fo.pending,
    fo.settle.terms.done.tables⟩

/-- Whether a step's end does not fault: no internal step faults and no place past the bound is taken, and every
invariant of the service and every instance's holds on the state the cascade leaves. -/
def FinishOut.ok {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} (fo : FinishOut L v shs) : Term .bool :=
  andT (.not fo.settle.faultT) (andT (allT (fo.invariants.map (·.2))) (allT (fo.checks.toList.map instHoldT)))

/-- What a step of the kind does to the state `S`, read off its terms: whether it takes place (neither faults nor is
refused, `Outcome.taken`), and the state after it where it does. Where the step reaches its end the state is the
end's; elsewhere it is Invalid, rejected (a command's still takes a counter), refused or a query, and the state stays. An
answer that breaks its request's rules and a clock line the state does not enable are refused, so no run takes them. -/
def StepOut.after {L : Layout} {v : ServiceV} {n : Nat} (S : SymState L v (shapes v)) :
    (inp : SymInput L v (shapes v) n) → StepOut L v (shapes v) inp.stepKind → Term .bool × SymState L v (shapes v)
  | .command .., .command o =>
    let admitted := andT o.callerOk (andT (allT (o.rules.map (·.2))) o.decided.ok)
    let reached := andT admitted (allT (o.decided.ensures.map (·.2)))
    (andT (.or (.not admitted) (allT (o.decided.ensures.map (·.2)))) (.or (.not reached) o.finish.ok),
      SymState.ite reached (o.finish.state S.now) { S with fresh := .add S.fresh (.int 1) })
  | .query .., .query _ => (tt, S)
  | .answer .., .answer o => (andT (allT (o.rules.map (·.2))) o.finish.ok, o.finish.state S.now)
  | .unmatched .., .unmatched _ => (.bool false, S)
  | .event .., .event o => (o.ok, o.state S.now)
  | .clock time _, .clock o => (andT o.taken o.finish.ok, o.finish.state time)

section
variable (L : Layout) {v : ServiceV} {n : Nat}

/-- Every name the input's terms carry was made below the counter `fresh` or is from outside (`Input.Valid`). -/
def SymInput.validT (fresh : Term .int) : SymInput L v (shapes v) n → Except EncodeGap (Term .bool)
  | .command i caller input => do
    let c ← need (lacksData v.caller) (atomsT L (.names fresh) v.caller caller)
    let x ← need (lacksData (v.commands.get i).input) (atomsT L (.names fresh) (v.commands.get i).input input)
    pure (andT c x)
  | .query .. | .clock .. | .unmatched .. => pure tt
  | .answer k _ _ value =>
    let t := answerTy (shapes v)[k].output (shapes v)[k].rejection
    need (lacksData t) (atomsT L (.names fresh) t value)
  | .event i value => need (lacksData (v.subscribes.get i).event) (atomsT L (.names fresh) (v.subscribes.get i).event value)

/-- Every id the input's terms carry that the service made is the value of a position of `shown` whose condition
holds (`Input.Shown`). -/
def SymInput.knownT (shown : List (Term .bool × Term (L.sort .id))) : SymInput L v (shapes v) n → Term .bool
  | .command i caller input => andT (Smt.knownT L shown v.caller caller) (Smt.knownT L shown (v.commands.get i).input input)
  | .query i caller input => andT (Smt.knownT L shown v.caller caller) (Smt.knownT L shown (v.queries.get i).input input)
  | .answer k _ _ value => Smt.knownT L shown (answerTy (shapes v)[k].output (shapes v)[k].rejection) value
  | .event i value => Smt.knownT L shown (v.subscribes.get i).event value
  | .clock _ (some ⟨j, k⟩) => Smt.knownT L shown (v.machines.get j).key k
  | .clock _ none | .unmatched .. => tt

end

/-- Each condition and-ed with none of the ones before it holding: the first that holds is the only one whose result
holds. -/
def firstPicks : List (Term .bool) → Term .bool → List (Term .bool)
  | [], _ => []
  | p :: ps, before => andT before p :: firstPicks ps (Term.share (andT before (.not p)))

/-- A symbolic input with the terms of its step. -/
abbrev KindStep (L : Layout) (v : ServiceV) (n : Nat) := (inp : SymInput L v (shapes v) n) × EncodedStep L v inp.stepKind

/-- One step of an unrolled run: its selector, the states before and after, each kind it may take, with the kind's
terms, and the id positions its out lines show, each under the condition that the step takes the kind that shows it. -/
structure UnrollStep (L : Layout) (v : ServiceV) (n : Nat) where
  sel : Term .int
  before : SymState L v (shapes v)
  after : SymState L v (shapes v)
  kinds : List (KindStep L v n)
  shows : List (Term .bool × Term (L.sort .id))

/-- Whether the selector `sel` takes the kind: it names the kind's input kind and the model is in the case the kind's
terms ask about (for an answer, that its slot holds the request). -/
def selectsT {L : Layout} {v : ServiceV} {n : Nat} (sel : Term .int) (k : KindStep L v n) : Term .bool :=
  andT (.eq sel (.int k.1.kind.pick)) k.2.out.case

/-- Whether the step takes the kind (`selectsT` of its selector). -/
def UnrollStep.picks {L : Layout} {v : ServiceV} {n : Nat} (st : UnrollStep L v n) (k : KindStep L v n) :
    Term .bool :=
  selectsT st.sel k

/-- An unrolled run before its goal: the datatypes, the types and sorts of its constants, its assertions, its steps,
the input kinds' encoding gaps, and the state its last step leaves (the initial state where it has none). -/
structure UnrollBase (L : Layout) (v : ServiceV) (n : Nat) where
  datatypes : List Datatype
  tys : List Ty
  vars : List SmtSort
  asserts : List (Term .bool)
  steps : List (UnrollStep L v n)
  gaps : List (SymInput L v (shapes v) n × EncodeGap)
  last : SymState L v (shapes v)

/-- The script of the run alone; `withGoal`'s script is it with the goal's assertion added. -/
def UnrollBase.script {L : Layout} {v : ServiceV} {n : Nat} (B : UnrollBase L v n) : Script :=
  ({ datatypes := B.datatypes, tys := B.tys, vars := B.vars, context := [], asserts := B.asserts } : TypedScript).script

/-- The unrolled run with `goal`, a term on its steps, as its last assertion. -/
def UnrollBase.withGoal {L : Layout} {v : ServiceV} {n : Nat} (B : UnrollBase L v n) (goal : Term .bool) : TypedScript :=
  ⟨B.datatypes, B.tys, B.vars, [], B.asserts ++ [goal]⟩

/-- The goal is the unrolled script's last assertion: a model of the script's assertions is one of the run's and of the
goal, and back. -/
theorem UnrollBase.holds_withGoal {L : Layout} {v : ServiceV} {n : Nat} {M : Model} (B : UnrollBase L v n) (goal : Term .bool) :
    (∀ a ∈ (B.withGoal goal).script.asserts, Holds M a) ↔ (∀ a ∈ B.asserts, Holds M a) ∧ Holds M goal := by
  simp [UnrollBase.withGoal, TypedScript.script, or_imp, forall_and]

section
variable (L : Layout)

/-- The collection of type `c` holding the items, in its slots, with the default items in the free ones; none when
they do not fit. -/
def collT (c : Ty) (item : List Ty) (xs : List (SlotItems (item.map L.sort)))
    (hs : L.sort c = .dt (L.dtOf c) := by rfl) : Option (Term (L.sort c)) := do
  let (_, n, dt) ← L.coll? c item
  let dflt ← (defaultItems L item).toOption
  if xs.length ≤ n then
    some ((slotsTerm (L.dtOf c) dt
      (xs.map (Term.bool true, ·) ++ List.replicate (n - xs.length) (Term.bool false, dflt))).cast hs.symm)
  else none

/-- The initial state as constants: the initial records, no instance, no pending request, time and counters 0. -/
def initState (v : ServiceV) : Option (SymState L v (shapes v)) := do
  let r ← embedT L v.records (Ty.up _ v.records_data v.init)
  let p ← collT L (pendingTable (shapes v)) [.dsl .fresh [], pendingEntry (shapes v)] []
  let tables ← tablesOf v.machines
  pure ⟨r, .int 0, .int 0, .int 0, p, tables⟩
where
  tablesOf : (ms : List (MachineV v.records v.event)) → Option (PerMachine (fun m => Term (L.sort m.table)) ms)
    | [] => some .nil
    | m :: ms => (collT L m.table [m.key, m.state] []).bind fun t => (tablesOf ms).map (.cons t)

end

/-- What an unrolled step asserts of the step its taken kind makes from the state `S`, beside its encoding: that it takes
place, for a step of a run (`StepGoal.taken`), or that it breaks a target, for search's break step (`breakT`). -/
abbrev StepGoal (L : Layout) (v : ServiceV) (n : Nat) := SymState L v (shapes v) → (inp : SymInput L v (shapes v) n) → StepOut L v (shapes v) inp.stepKind → Term .bool

/-- A run's step takes place: it neither faults nor is refused (`StepOut.after`). -/
def StepGoal.taken {L : Layout} {v : ServiceV} {n : Nat} : StepGoal L v n := fun S inp out => (out.after S inp).1

/-- What one input kind adds to a step of an unrolled run: the kind with its terms, the condition that it is the one
taken, the assertion of its step where it is, and the state its step leaves. -/
structure KindPart (L : Layout) (v : ServiceV) (n : Nat) where
  kind : KindStep L v n
  picks : Term .bool
  assert : Term .bool
  after : SymState L v (shapes v)

/-- What one step adds to an unrolled run: the types of its constants, its assertions, the step, the input kinds'
encoding gaps, and the constant after its last. -/
structure StepPart (L : Layout) (v : ServiceV) (n : Nat) where
  tys : List Ty
  asserts : List (Term .bool)
  step : UnrollStep L v n
  gaps : List (SymInput L v (shapes v) n × EncodeGap)
  next : Nat

/-- What some steps add to an unrolled run: the types of their constants, their assertions, the steps, the input
kinds' encoding gaps, and the state the last step leaves (the state they start from where there is none). -/
structure UnrollPart (L : Layout) (v : ServiceV) (n : Nat) where
  tys : List Ty
  asserts : List (Term .bool)
  steps : List (UnrollStep L v n)
  gaps : List (SymInput L v (shapes v) n × EncodeGap)
  last : SymState L v (shapes v)

section
variable (L : Layout) (T : List TypeDecl) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L v (shapes v))

/-- What one input kind adds to a step of an unrolled run from `S` with the selector `sel`, after the steps whose out
lines show `shown`: the kind and the condition that it is the one taken (`picks`), the assertion that where it is taken
its step from `S` holds with a well-formed input within the written bounds of valid names whose made ids are shown,
stays within the bounds and meets `goal`, and the state its step leaves; or the gap of its encoding. -/
def unrollKind (goal : StepGoal L v senv.nT) (S : SymState L v (shapes v)) (shown : List (Term .bool × Term (L.sort .id))) (sel : Term .int)
    (inp : SymInput L v (shapes v) senv.nT) : Except (SymInput L v (shapes v) senv.nT × EncodeGap) (KindPart L v senv.nT) :=
  match encodeStep L T P v senv S inp, inp.validT L S.fresh, need (lacksDatas inp.dataTys) (inp.wf L) with
  | .ok t, .ok valid, .ok wf =>
    let picks := selectsT sel ⟨inp, t⟩
    .ok ⟨⟨inp, t⟩, picks,
      .or (.not picks)
        (andT wf (andT (inputT L inp) (andT t.codes (andT t.sites (andT t.cond
          (andT (goal S inp t.out) (andT valid (inp.knownT L shown)))))))),
      (t.out.after S inp).2⟩
  | .error r, _, _ | _, .error r, _ | _, _, .error r => .error (inp, r)

/-- One step of an unrolled run, step `i` (from 0) from `S` after steps whose out lines show `shown`, with its selector
at the constant `b`, then its kinds' inputs: the types of its constants, its assertions (each kind's, whose step meets
`goal`, then that one kind is taken), the step, the kinds' encoding gaps, and the constant after its last. The state after is the taken kind's (`S`
where none is, which the last assertion rules out), and so are the ids it shows. Answers are no kind of the first
step, since no request waits in the initial state. A step whose pick `p` is fixed encodes only the kinds of that
pick, with every kind's constants still declared, so its constants are the same whatever the pick. -/
def unrollOne (goal : StepGoal L v senv.nT) (S : SymState L v (shapes v)) (shown : List (Term .bool × Term (L.sort .id))) (i b : Nat)
    (p : Option (PickKind v)) : StepPart L v senv.nT :=
  let sel : Term .int := .var b
  let (inps, e) := placeKinds (unrollKinds v (shapes v) senv.nT (i != 0)) (b + 1)
  let rs := (inps.filter fun inp => p.all (· == inp.kind)).map fun inp => unrollKind L T P v senv goal S shown sel inp
  let oks := rs.filterMap fun | .ok x => some x | .error _ => none
  let gaps := rs.filterMap fun | .error x => some x | .ok _ => none
  let S' := (oks.foldr (fun x r => SymState.ite x.picks x.after r) S).share
  let shows := (oks.zip (firstPicks (oks.map (·.picks)) tt)).flatMap fun (x, g) =>
    guardIds g (x.kind.2.out.shownT L x.kind.1)
  ⟨[.int] ++ inps.flatMap (·.tys), oks.map (·.assert) ++ [anyT (oks.map (·.picks))], ⟨sel, S, S', oks.map (·.kind), shows⟩,
    gaps, e⟩

/-- The steps of an unrolled run from step `i`, one per pick of `fs` (none: every kind), from `S` after steps whose out
lines show `shown`, with the first selector at the constant `b`. -/
def unrollSteps (S : SymState L v (shapes v)) (shown : List (Term .bool × Term (L.sort .id))) (i b : Nat) :
    List (Option (PickKind v)) → UnrollPart L v senv.nT
  | [] => ⟨[], [], [], [], S⟩
  | p :: fs =>
    let o := unrollOne L T P v senv .taken S shown i b p
    let r := unrollSteps o.step.after (shown ++ o.step.shows) (i + 1) o.next fs
    ⟨o.tys ++ r.tys, o.asserts ++ r.asserts, o.step :: r.steps, o.gaps ++ r.gaps, r.last⟩

/-- The run of no step: the initial state as constants, and the layout's datatypes. -/
def initBase : Except EncodeGap (UnrollBase L v senv.nT) := do
  -- The initial records have a term where they fit the slots (`embedV`); else a bound is below them.
  let S0 ← need (if (embedV L v.records (Ty.up _ v.records_data v.init)).isSome then .layout (.type v.records)
    else .unencodable (.slots v.records)) (initState L v)
  let dts ← need (.layout (.type v.records)) L.datatypes?
  pure ⟨dts, [], [], [], [], [], S0⟩

/-- The run `B` with one step per pick of `fs` after its steps, from the state its last step leaves. -/
def extendBase (B : UnrollBase L v senv.nT) (fs : List (Option (PickKind v))) : Except EncodeGap (UnrollBase L v senv.nT) := do
  let r := unrollSteps L T P v senv B.last (B.steps.flatMap (·.shows)) B.steps.length B.tys.length fs
  let vars ← r.tys.mapM fun ty => need (lacks ty) (L.srt? ty)
  pure ⟨B.datatypes, B.tys ++ r.tys, B.vars ++ vars, B.asserts ++ r.asserts, B.steps ++ r.steps, B.gaps ++ r.gaps,
    r.last⟩

/-- The runs of one input per pick of `fs` from the initial state, before a goal: what every goal on those steps
shares. -/
def unrollBase (fs : List (Option (PickKind v))) : Except EncodeGap (UnrollBase L v senv.nT) := do
  extendBase L T P v senv (← initBase L v senv) fs

/-- The run of no step starts at the initial state. -/
theorem initBase_ok {B : UnrollBase L v senv.nT} (hB : initBase L v senv = .ok B) :
    initState L v = some B.last ∧ L.datatypes? = some B.datatypes ∧ B.tys = [] ∧ B.vars = [] ∧ B.asserts = [] ∧
      B.steps = [] ∧ B.gaps = [] := by
  simp only [initBase] at hB
  obtain ⟨S0, hS0, hB⟩ := bind_ok.1 hB
  obtain ⟨dts, hdts, hB⟩ := bind_ok.1 hB
  cases pure_ok.1 hB
  exact ⟨need_ok.1 hS0, need_ok.1 hdts, rfl, rfl, rfl, rfl, rfl⟩

/-- The runs declare each variable at its type's sort. -/
theorem unrollBase_vars {fs : List (Option (PickKind v))} {B : UnrollBase L v senv.nT} (hB : unrollBase L T P v senv fs = .ok B) :
    B.tys.mapM L.srt? = some B.vars := by
  simp only [unrollBase] at hB
  obtain ⟨B0, h0, hB⟩ := bind_ok.1 hB
  obtain ⟨-, -, ht, hv, -⟩ := initBase_ok L v senv h0
  simp only [extendBase] at hB
  obtain ⟨vars, hvars, hB⟩ := bind_ok.1 hB
  cases pure_ok.1 hB
  simpa [ht, hv] using mapM_need hvars

/-- The runs declare the layout's datatypes. -/
theorem unrollBase_dts {fs : List (Option (PickKind v))} {B : UnrollBase L v senv.nT} (hB : unrollBase L T P v senv fs = .ok B) :
    L.datatypes? = some B.datatypes := by
  simp only [unrollBase] at hB
  obtain ⟨B0, h0, hB⟩ := bind_ok.1 hB
  obtain ⟨-, hd, -⟩ := initBase_ok L v senv h0
  simp only [extendBase] at hB
  obtain ⟨_, -, hB⟩ := bind_ok.1 hB
  cases pure_ok.1 hB
  exact hd

end

/-- The kind a step of an unrolled run takes in the model: the first it picks. The state after the step is that
kind's, and a goal reads that kind's terms. -/
def UnrollStep.taken {L : Layout} {v : ServiceV} {n : Nat} (M : Model) (st : UnrollStep L v n) :
    Option (KindStep L v n) :=
  st.kinds.find? fun k => (st.picks k).denote M |>.toBool

/-- The input each step of an unrolled run took in the model: the kind it takes, decoded. -/
def UnrollStep.decode {v : ServiceV} {n : Nat} (M : Model) (L : Layout) (hc : v.caller.isData = true)
    (st : UnrollStep L v n) : Option (Input v) := do
  let ⟨inp, _⟩ ← st.taken M
  inp.decode M L hc

end Tazuna.Smt
