import Tazuna.Smt.ShownStep

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

/-- The input kinds a step of an unrolled run can take, in selector order, each with how many constants its terms take
and its terms from a given constant on. A query writes nothing, but responds; a response that matches no request is
notEnabled, so it is no kind. -/
def unrollKinds {L : Layout} (v : ServiceV T) (lf : LayoutFacts v) (n : Nat) (responses : Bool) :
    List (Nat × (Nat → SymInput L v lf n)) :=
  (PickKind.all v).flatMap fun k => (k.inputs lf n responses).map fun f => ((f 0).tys.length, f)

theorem mem_unrollKinds {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} {ans : Bool}
    {p : Nat × (Nat → SymInput L v lf n)} (hp : p ∈ unrollKinds (L := L) v lf n ans) :
    ((((∃ i, i ∈ List.finRange v.commands.length ∧ (2, fun b => .command i (.var b) (.var (b + 1))) = p) ∨
          ∃ i, i ∈ List.finRange v.queries.length ∧ (2, fun b => .query i (.var b) (.var (b + 1))) = p) ∨
        p ∈ (if ans then (List.finRange lf.shapes.length).flatMap fun k => (List.finRange n).map fun j =>
          (2, fun b => .response k j (.var b) (.var (b + 1))) else [])) ∨
        ∃ i, i ∈ List.finRange v.subscriptions.length ∧ (1, fun b => .event i (.var b)) = p) ∨
      p = (1, fun b => .clock (.var b)) ∨
        ∃ j, j ∈ v.timed ∧ (1, fun b => .timer j (.var b)) = p := by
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

theorem mem_unrollKinds_of {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} {ans : Bool}
    (k : PickKind v) {f : Nat → SymInput L v lf n} (hf : f ∈ k.inputs lf n ans) :
    ((f 0).tys.length, f) ∈ unrollKinds v lf n ans :=
  List.mem_flatMap.2 ⟨k, k.mem_all, List.mem_map_of_mem hf⟩

def PickKind.pick {v : ServiceV T} (k : PickKind v) : Nat := (PickKind.all v).idxOf k

theorem PickKind.pick_lt {v : ServiceV T} (k : PickKind v) : k.pick < (PickKind.all v).length :=
  List.idxOf_lt_length_of_mem k.mem_all

theorem PickKind.getElem?_pick {v : ServiceV T} (k : PickKind v) : (PickKind.all v)[k.pick]? = some k := by
  rw [List.getElem?_eq_getElem k.pick_lt]
  exact congrArg some (List.getElem_idxOf k.pick_lt)

theorem PickKind.pick_inj {v : ServiceV T} {a b : PickKind v} (h : a.pick = b.pick) : a = b :=
  Option.some.inj (a.getElem?_pick.symm.trans (h ▸ b.getElem?_pick))

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}

/-- The kinds with their terms at consecutive constants from `b` on, and the constant after the last. -/
def placeKinds : List (Nat × (Nat → SymInput L v lf n)) → Nat → List (SymInput L v lf n) × Nat
  | [], b => ([], b)
  | (w, f) :: ks, b => let (xs, e) := placeKinds ks (b + w); (f b :: xs, e)

end

def SymState.ite {L : Layout} {v : ServiceV T} (c : Term .bool) (a b : SymState L v) : SymState L v :=
  ⟨.ite c a.data b.data, .ite c a.now b.now, .ite c a.fresh b.fresh, .ite c a.nextId b.nextId,
    .ite c a.pending b.pending, PerMachine.zipWith (fun x y => Term.ite c x y) a.machines b.machines⟩

def SymState.share {L : Layout} {v : ServiceV T} (S : SymState L v) : SymState L v :=
  ⟨S.data.share, S.now.share, S.fresh.share, S.nextId.share, S.pending.share, S.machines.map Term.share⟩

def FinishOut.state {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (fo : FinishOut L v lf) (now : Term .int) : SymState L v :=
  ⟨fo.settle.terms.done.data, now, fo.settle.terms.fresh, fo.settle.terms.done.nextId, fo.pending,
    fo.settle.terms.done.tables⟩

def FinishOut.ok {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (fo : FinishOut L v lf) : Term .bool :=
  andT (.not fo.settle.faultT) (andT (allT (fo.invariants.map (·.2))) (allT (fo.checks.toList.map instHoldT)))

/-- What a step of the kind does to the state `S`, read off its terms: whether it takes place (ends in neither fault nor
notEnabled, `Outcome.taken`), and the state after it where it does. Where the step reaches its end the state is the
end's; a rejected command's is the state past one counter (`Step.haltState`); elsewhere it is Invalid, notEnabled, a
fault or a query, and the state stays. A response that breaks its query's ensures and a clock line the state does not
enable are notEnabled, so no run takes them. -/
def StepOut.after {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (S : SymState L v) :
    (inp : SymInput L v lf n) → StepOut L v lf inp.stepKind → Term .bool × SymState L v
  | .command .., .command o =>
    let admitted := andT o.callerOk (andT (allT (o.rules.map (·.2))) o.decided.ok)
    let reached := andT admitted (allT (o.decided.ensures.map (·.2)))
    let rejected := andT o.callerOk (andT (allT (o.rules.map (·.2))) (.not o.decided.ok))
    (andT (.or (.not admitted) (allT (o.decided.ensures.map (·.2)))) (.or (.not reached) o.finish.ok),
      SymState.ite reached (o.finish.state S.now) { S with fresh := .ite rejected (.add S.fresh (.int 1)) S.fresh })
  | .query .., .query _ => (tt, S)
  | .response .., .response o => (andT o.holds o.finish.ok, o.finish.state S.now)
  | .event .., .event o => (o.ok, o.state S.now)
  | .clock advance, .clock o => (andT o.taken o.finish.ok, o.finish.state (.share (.add S.now advance)))
  | .timer .., .clock o => (andT o.taken o.finish.ok, o.finish.state S.now)

section
variable (L : Layout) {P : List (AnySite T)} {v : ServiceV T} {n : Nat}

/-- Every name the input's terms carry was made below the counter `fresh` or is from outside (`Input.Valid`). -/
def SymInput.validT {lf : LayoutFacts v} (h : InputsCoded L lf) (fresh : Term .int) : SymInput L v lf n → Term .bool
  | .command i caller payload => andT (atomsOf h.caller (.names fresh) caller) (atomsOf (h.command i) (.names fresh) payload)
  | .query .. | .clock .. | .timer .. => tt
  | .response k _ _ value => atomsOf (h.response k) (.names fresh) value
  | .event i value => atomsOf (h.event i) (.names fresh) value

/-- Every id the input's terms carry that the service made is the value of a position of `shown` whose condition
holds (`Input.Shown`). -/
def SymInput.knownT {lf : LayoutFacts v} (shown : List (Term .bool × Term (L.sort .id))) : SymInput L v lf n → Term .bool
  | .command i caller payload => andT (Smt.knownT L T shown v.caller caller) (Smt.knownT L T shown (v.commands.get i).payload payload)
  | .query i caller payload => andT (Smt.knownT L T shown v.caller caller) (Smt.knownT L T shown (v.queries.get i).payload payload)
  | .response k _ _ value => Smt.knownT L T shown (responseTy lf.shapes[k].result lf.shapes[k].rejection) value
  | .event i value => Smt.knownT L T shown (v.subscriptions.get i).event value
  | .timer j k => Smt.knownT L T shown (v.machines.get j).key k
  | .clock _ => tt

end

/-- Each condition and-ed with none of the ones before it holding: the first that holds is the only one whose result
holds. -/
def firstPicks : List (Term .bool) → Term .bool → List (Term .bool)
  | [], _ => []
  | p :: ps, before => andT before p :: firstPicks ps (Term.share (andT before (.not p)))

abbrev KindStep (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (n : Nat) := (inp : SymInput L v lf n) × EncodedStep L v lf inp.stepKind

/-- One step of an unrolled run: its selector, the states before and after, each kind it may take, with the kind's
terms, and the id positions its out lines show, each under the condition that the step takes the kind that shows it. -/
structure UnrollStep (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (n : Nat) where
  sel : Term .int
  before : SymState L v
  after : SymState L v
  kinds : List (KindStep L v lf n)
  shows : List (Term .bool × Term (L.sort .id))

/-- Whether the selector `sel` takes the kind: it names the kind's input kind and the model is in the case the kind's
terms ask about (for a response, that its slot holds the request). -/
def selectsT {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (sel : Term .int) (k : KindStep L v lf n) : Term .bool :=
  andT (.eq sel (.int k.1.kind.pick)) k.2.out.case

def UnrollStep.picks {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (st : UnrollStep L v lf n) (k : KindStep L v lf n) :
    Term .bool :=
  selectsT st.sel k

/-- An unrolled run before its goal: the datatypes, the types and sorts of its constants, its assertions, its steps,
and the state its last step leaves (the initial state where it has none). -/
structure UnrollBase (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (n : Nat) where
  datatypes : List Datatype
  tys : List Ty
  vars : List SmtSort
  asserts : List (Term .bool)
  steps : List (UnrollStep L v lf n)
  last : SymState L v

def UnrollBase.tree {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (B : UnrollBase L v lf n) : TreeScript :=
  { datatypes := B.datatypes, vars := B.vars, asserts := B.asserts, shows := List.range B.tys.length }

def UnrollBase.withGoal {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (B : UnrollBase L v lf n) (goal : Term .bool) : TypedScript :=
  .ofTrees B.datatypes B.tys B.vars [] (B.asserts ++ [goal])

theorem UnrollBase.holds_withGoal {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} {M : SolverModel} (B : UnrollBase L v lf n) (goal : Term .bool) :
    (∀ a ∈ (B.withGoal goal).tree.asserts, Holds M a) ↔ (∀ a ∈ B.asserts, Holds M a) ∧ Holds M goal := by
  simp [UnrollBase.withGoal, TypedScript.ofTrees_tree, or_imp, forall_and, holds_strip]


/-- What an unrolled step asserts of the step its taken kind makes from the state `S`, beside its encoding: that it takes
place, for a step of a run (`StepGoal.taken`), or that it breaks a target, for search's break step (`breakT`). -/
abbrev StepGoal (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (n : Nat) := SymState L v → (inp : SymInput L v lf n) → StepOut L v lf inp.stepKind → Term .bool

def StepGoal.taken {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} : StepGoal L v lf n := fun S inp out => (out.after S inp).1

structure KindPart (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (n : Nat) where
  kind : KindStep L v lf n
  picks : Term .bool
  assert : Term .bool
  after : SymState L v

structure StepPart (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (n : Nat) where
  tys : List Ty
  sorts : List SmtSort
  asserts : List (Term .bool)
  step : UnrollStep L v lf n
  next : Nat

/-- What some steps add to an unrolled run: the types of their constants and their sorts, their assertions, the steps,
and the state the last step leaves (the state they start from where there is none). -/
structure UnrollPart (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (n : Nat) where
  tys : List Ty
  sorts : List SmtSort
  asserts : List (Term .bool)
  steps : List (UnrollStep L v lf n)
  last : SymState L v

section
variable (L : Layout) (P : List (AnySite T)) (v : ServiceV T) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)

/-- What one input kind adds to a step of an unrolled run from `S` with the selector `sel`, after the steps whose out
lines show `shown`: the kind and the condition that it is the one taken (`picks`), the assertion that where it is taken
its step from `S` holds with a well-formed input within the written bounds of valid names whose made ids are shown,
stays within the bounds and meets `goal`, and the state its step leaves. -/
def unrollKind (goal : StepGoal L v lf senv.nT) (S : SymState L v) (shown : List (Term .bool × Term (L.sort .id))) (sel : Term .int)
    (inp : SymInput L v lf senv.nT) : KindPart L v lf senv.nT :=
  let t := encodeStep L P v senv S inp
  let picks := selectsT sel ⟨inp, t⟩
  ⟨⟨inp, t⟩, picks,
    .or (.not picks)
      (andT (inp.wfT senv.inputs) (andT (inputT L inp) (andT t.codes (andT t.sites (andT t.cond
        (andT (goal S inp t.out) (andT (inp.validT L senv.inputs S.fresh) (inp.knownT L shown)))))))),
    (t.out.after S inp).2⟩

/-- One step of an unrolled run, step `i` (from 0) from `S` after steps whose out lines show `shown`, with its selector
at the constant `b`, then its kinds' inputs: the types of its constants, its assertions (each kind's, whose step meets
`goal`, then that one kind is taken), the step, and the constant after its last. The state after is the taken kind's (`S`
where none is, which the last assertion rules out), and so are the ids it shows. Responses are no kind of the first
step, since no request waits in the initial state. A step whose pick `p` is fixed encodes only the kinds of that
pick, with every kind's constants still declared, so its constants are the same whatever the pick. -/
def unrollOne (goal : StepGoal L v lf senv.nT) (S : SymState L v) (shown : List (Term .bool × Term (L.sort .id))) (i b : Nat)
    (p : Option (PickKind v)) : StepPart L v lf senv.nT :=
  let sel : Term .int := .var b
  let (inps, e) := placeKinds (unrollKinds v lf senv.nT (i != 0)) (b + 1)
  let oks := (inps.filter fun inp => p.all (· == inp.kind)).map fun inp => unrollKind L P v senv goal S shown sel inp
  let S' := (oks.foldr (fun x r => SymState.ite x.picks x.after r) S).share
  let shows := (oks.zip (firstPicks (oks.map (·.picks)) tt)).flatMap fun (x, g) =>
    guardIds g (x.kind.2.out.shownT L x.kind.1)
  ⟨[.int] ++ inps.flatMap (·.tys), [.int] ++ inps.flatMap (·.sorts senv.inputs), oks.map (·.assert) ++ [anyT (oks.map (·.picks))], ⟨sel, S, S', oks.map (·.kind), shows⟩, e⟩

/-- The steps of an unrolled run from step `i`, one per pick of `fs` (none: every kind), from `S` after steps whose out
lines show `shown`, with the first selector at the constant `b`. -/
def unrollSteps (S : SymState L v) (shown : List (Term .bool × Term (L.sort .id))) (i b : Nat) :
    List (Option (PickKind v)) → UnrollPart L v lf senv.nT
  | [] => ⟨[], [], [], [], S⟩
  | p :: fs =>
    let o := unrollOne L P v senv .taken S shown i b p
    let r := unrollSteps o.step.after (shown ++ o.step.shows) (i + 1) o.next fs
    ⟨o.tys ++ r.tys, o.sorts ++ r.sorts, o.asserts ++ r.asserts, o.step :: r.steps, r.last⟩

def initBase : UnrollBase L v lf senv.nT := ⟨senv.datatypes, [], [], [], [], senv.init.1⟩

def extendBase (B : UnrollBase L v lf senv.nT) (fs : List (Option (PickKind v))) : UnrollBase L v lf senv.nT :=
  let r := unrollSteps L P v senv B.last (B.steps.flatMap (·.shows)) B.steps.length B.tys.length fs
  ⟨B.datatypes, B.tys ++ r.tys, B.vars ++ r.sorts, B.asserts ++ r.asserts, B.steps ++ r.steps, r.last⟩

def unrollBase (fs : List (Option (PickKind v))) : UnrollBase L v lf senv.nT :=
  extendBase L P v senv (initBase L P v senv) fs

theorem initBase_ok :
    initState L lf = some (initBase L P v senv).last ∧ L.datatypes? lf.table = some (initBase L P v senv).datatypes ∧
      (initBase L P v senv).tys = [] ∧ (initBase L P v senv).vars = [] ∧ (initBase L P v senv).asserts = [] ∧
      (initBase L P v senv).steps = [] :=
  ⟨need_ok.1 senv.init.2, senv.hdatatypes, rfl, rfl, rfl, rfl⟩

theorem unrollOne_sorts (goal : StepGoal L v lf senv.nT) (S : SymState L v) (shown : List (Term .bool × Term (L.sort .id)))
    (i b : Nat) (p : Option (PickKind v)) :
    (unrollOne L P v senv goal S shown i b p).tys.mapM L.sort? = some (unrollOne L P v senv goal S shown i b p).sorts := by
  simp only [unrollOne]
  rw [List.mapM_append, mapM_flatMap_some (SymInput.sorts_eq senv.inputs)]
  rfl

theorem unrollSteps_sorts (S : SymState L v) (shown : List (Term .bool × Term (L.sort .id))) (i b : Nat) :
    (fs : List (Option (PickKind v))) →
      (unrollSteps L P v senv S shown i b fs).tys.mapM L.sort? = some (unrollSteps L P v senv S shown i b fs).sorts
  | [] => rfl
  | p :: fs => by
    simp only [unrollSteps, List.mapM_append, unrollOne_sorts, unrollSteps_sorts _ _ _ _ fs]
    rfl

theorem unrollBase_vars {fs : List (Option (PickKind v))} {B : UnrollBase L v lf senv.nT} (hB : unrollBase L P v senv fs = B) :
    B.tys.mapM L.sort? = some B.vars := by
  subst hB
  simp only [unrollBase, extendBase, initBase, List.nil_append, List.flatMap_nil, List.length_nil]
  exact unrollSteps_sorts L P v senv _ _ _ _ fs

theorem unrollBase_dts {fs : List (Option (PickKind v))} {B : UnrollBase L v lf senv.nT} (hB : unrollBase L P v senv fs = B) :
    L.datatypes? lf.table = some B.datatypes :=
  hB ▸ senv.hdatatypes

end

def UnrollStep.taken {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (M : SolverModel) (st : UnrollStep L v lf n) :
    Option (KindStep L v lf n) :=
  st.kinds.find? fun k => (st.picks k).denote M |>.toBool

def UnrollStep.decode {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (M : SolverModel) (L : Layout) (hc : v.caller.isStructureFree T = true)
    (st : UnrollStep L v lf n) : Option (Input v) := do
  let ⟨inp, _⟩ ← st.taken M
  inp.decode M L hc

end Tazuna.Smt
