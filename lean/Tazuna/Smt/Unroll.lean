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
    ((((∃ i, i ∈ List.finRange v.commands.length ∧ (2, fun b => .command i b (b + 1)) = p) ∨
          ∃ i, i ∈ List.finRange v.queries.length ∧ (2, fun b => .query i b (b + 1)) = p) ∨
        p ∈ (if ans then (List.finRange lf.shapes.length).flatMap fun k => (List.finRange n).map fun j =>
          (2, fun b => .response k j b (b + 1)) else [])) ∨
        ∃ i, i ∈ List.finRange v.subscriptions.length ∧ (1, fun b => .event i b) = p) ∨
      p = (1, fun b => .clock b) ∨
        ∃ j, j ∈ v.timed ∧ (1, fun b => .timer j b) = p := by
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

def SymState.ite {L : Layout} {v : ServiceV T} (c : Tm .bool) (a b : SymState L v) : B (SymState L v) := do
  pure ⟨← B.ite c a.data b.data, ← B.ite c a.now b.now, ← B.ite c a.fresh b.fresh, ← B.ite c a.nextId b.nextId,
    ← B.ite c a.pending b.pending, ← PerMachine.zipWithM (fun x y => B.ite c x y) a.machines b.machines⟩

section
variable {L : Layout} {v : ServiceV T}
open TermTable

theorem machinesIte_made {c : Tm .bool} : {ms : List (MachineV T v.data v.event)} →
    {a b : PerMachine (fun m => Tm (L.sort m.table)) ms} → {st : Interning} → c.Valid st.tab →
    (∀ p ∈ a.toSigma, p.2.Valid st.tab) → (∀ p ∈ b.toSigma, p.2.Valid st.tab) →
    Made st (PerMachine.zipWithM (fun x y => B.ite c x y) a b st) fun X r => (∀ p ∈ r.toSigma, p.2.Valid X) ∧
      ∀ M sms, (X.Holds M c → MachinesRel X M L ms a sms → MachinesRel X M L ms r sms) ∧
        (¬ X.Holds M c → MachinesRel X M L ms b sms → MachinesRel X M L ms r sms)
  | [], .nil, .nil, _, _, _, _ => Made.pure' fun _ _ => ⟨fun _ h => (nomatch h), fun _ sms => by cases sms; exact
      ⟨fun _ h => h, fun _ h => h⟩⟩
  | _ :: ms, .cons x xs, .cons y ys, st, hc, ha, hb => by
    show Made st ((do pure (PerMachine.cons (← B.ite c x y) (← PerMachine.zipWithM (fun x y => B.ite c x y) xs ys))) st) _
    refine Made.bind' (B.ite_made hc (ha ⟨_, x⟩ (by simp [PerMachine.toSigma])) (hb ⟨_, y⟩ (by simp [PerMachine.toSigma]))) fun r st1 h1 hr => ?_
    refine Made.bind' (machinesIte_made (hc.le h1) (fun z hz => (ha z (by simp [PerMachine.toSigma, hz])).le h1)
      (fun z hz => (hb z (by simp [PerMachine.toSigma, hz])).le h1)) fun rs st2 h2 hrs => Made.pure' fun X hX => ?_
    have hr' := hr X (h2.trans hX)
    have hrs' := hrs X hX
    refine ⟨fun z hz => ?_, fun M sms => ?_⟩
    · simp only [PerMachine.toSigma, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hr'.1
      · exact hrs'.1 z hz
    · cases sms with
      | cons insts sms =>
        refine ⟨fun h hm => ?_, fun h hm => ?_⟩
        · obtain ⟨⟨tbl, ht, he⟩, hm⟩ := hm
          refine ⟨⟨tbl, ?_, he⟩, (hrs'.2 M sms).1 h hm⟩
          rw [hr'.2 M, show (X.den M c.id).toBool = true from h]; exact ht
        · obtain ⟨⟨tbl, ht, he⟩, hm⟩ := hm
          refine ⟨⟨tbl, ?_, he⟩, (hrs'.2 M sms).2 h hm⟩
          rw [hr'.2 M, show (X.den M c.id).toBool = false from Bool.eq_false_iff.2 h]; exact ht

/-- The state `SymState.ite` builds is `a`'s where `c` holds and `b`'s elsewhere. -/
theorem SymState.ite_made {c : Tm .bool} {a b : SymState L v} {st : Interning} (hc : c.Valid st.tab)
    (ha : a.Valid st.tab) (hb : b.Valid st.tab) :
    Made st (SymState.ite c a b st) fun X S => S.Valid X ∧ ∀ (lf : LayoutFacts v) M s,
      (X.Holds M c → StateRel X M L lf a s → StateRel X M L lf S s) ∧
        (¬ X.Holds M c → StateRel X M L lf b s → StateRel X M L lf S s) := by
  unfold SymState.ite
  refine Made.bind' (B.ite_made hc ha.1 hb.1) fun d st1 h1 hd => ?_
  refine Made.bind' (B.ite_made (hc.le h1) (ha.2.1.le h1) (hb.2.1.le h1)) fun nw st2 h2 hnw => ?_
  refine Made.bind' (B.ite_made (hc.le (h1.trans h2)) (ha.2.2.1.le (h1.trans h2)) (hb.2.2.1.le (h1.trans h2)))
    fun fr st3 h3 hfr => ?_
  have l3 := h1.trans (h2.trans h3)
  refine Made.bind' (B.ite_made (hc.le l3) (ha.2.2.2.1.le l3) (hb.2.2.2.1.le l3)) fun ni st4 h4 hni => ?_
  have l4 := l3.trans h4
  refine Made.bind' (B.ite_made (hc.le l4) (ha.2.2.2.2.1.le l4) (hb.2.2.2.2.1.le l4)) fun pe st5 h5 hpe => ?_
  have l5 := l4.trans h5
  refine Made.bind' (machinesIte_made (hc.le l5) (fun p hp => (ha.2.2.2.2.2 p hp).le l5)
    (fun p hp => (hb.2.2.2.2.2 p hp).le l5)) fun ms st6 h6 hms =>
    Made.pure' fun X hX => ?_
  have e1 := hd X (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans hX)))))
  have e2 := hnw X (h3.trans (h4.trans (h5.trans (h6.trans hX))))
  have e3 := hfr X (h4.trans (h5.trans (h6.trans hX)))
  have e4 := hni X (h5.trans (h6.trans hX))
  have e5 := hpe X (h6.trans hX)
  have e6 := hms X hX
  refine ⟨⟨e1.1, e2.1, e3.1, e4.1, e5.1, e6.1⟩, fun lf M s => ⟨fun h hR => ?_, fun h hR => ?_⟩⟩
  · have ht : (X.den M c.id).toBool = true := h
    have hR' := hR
    exact ⟨by rw [e1.2 M, ht]; exact hR'.data, by rw [e2.2 M, ht]; exact hR'.now, by rw [e3.2 M, ht]; exact hR'.fresh,
      by rw [e4.2 M, ht]; exact hR'.nextId, by rw [e5.2 M, ht]; exact hR'.pending, (e6.2 M _).1 h hR'.machines⟩
  · have ht : (X.den M c.id).toBool = false := Bool.eq_false_iff.2 h
    have hR' := hR
    exact ⟨by rw [e1.2 M, ht]; exact hR'.data, by rw [e2.2 M, ht]; exact hR'.now, by rw [e3.2 M, ht]; exact hR'.fresh,
      by rw [e4.2 M, ht]; exact hR'.nextId, by rw [e5.2 M, ht]; exact hR'.pending, (e6.2 M _).2 h hR'.machines⟩

end

def FinishOut.state {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (fo : FinishOut L v lf) (now : Tm .int) : SymState L v :=
  ⟨fo.settle.terms.done.data, now, fo.settle.terms.fresh, fo.settle.terms.done.nextId, fo.pending,
    fo.settle.terms.done.tables⟩

def FinishOut.ok {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (fo : FinishOut L v lf) : B (Tm .bool) := do
  B.andT (← B.not (← fo.settle.faultT))
    (← B.andT (← B.allT (fo.invariants.map (·.2))) (← B.allT (← fo.checks.toList.mapM instHoldT)))

open TermTable in
/-- The finish is ok where its cascade neither faults nor overflows, every invariant holds and no instance check is
broken. -/
theorem FinishOut.ok_made {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {fo : FinishOut L v lf} {st : Interning}
    (hf : fo.Valid st.tab) :
    Made st (fo.ok st) fun X c => c.Valid X ∧ ∀ M, (X.Holds M c ↔
      ¬ (X.Holds M fo.settle.terms.fault ∨ X.Holds M fo.settle.over) ∧ (∀ p ∈ fo.invariants, X.Holds M p.2) ∧
        ∀ cs ∈ fo.checks.toList, instBroken X M cs = []) := by
  unfold FinishOut.ok
  refine Made.bind' (SettleOut.faultT_made hf.1) fun ft st1 h1 hft => ?_
  refine Made.bind' (B.not_made (hft _ (Le.refl _)).1) fun nf st2 h2 hnf => ?_
  have l2 := h1.trans h2
  refine Made.bind' (B.allT_made (as := fo.invariants.map (·.2)) fun a ha => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha; exact (hf.2.2.2.2.1 p hp).le l2) fun iv st3 h3 hiv => ?_
  have l3 := l2.trans h3
  refine Made.bind' (Made.mapM (R := fun cs X h => h.Valid X ∧ ∀ M, (X.Holds M h ↔ instBroken X M cs = [])) _
    fun cs hcs st' h' => ?_) fun hs st4 h4 hhs => ?_
  · obtain ⟨p, hp, rfl⟩ := PerMachine.mem_toList _ cs hcs
    exact instHoldT_made fun c hc => ⟨((hf.2.2.2.2.2 p hp c hc).1).le (l3.trans h'),
      fun q hq => ((hf.2.2.2.2.2 p hp c hc).2.2 q hq).le (l3.trans h')⟩
  have hhs' := hhs _ (Le.refl _)
  refine Made.bind' (B.allT_made (as := hs) fun a ha => by
    obtain ⟨_, -, h⟩ := forall2_mem_right hhs' a ha; exact h.1) fun ck st5 h5 hck => ?_
  have l5 := l3.trans (h4.trans h5)
  refine Made.bind' (B.andT_holds ((hiv _ (h4.trans h5)).1) (hck _ (Le.refl _)).1) fun r st6 h6 hr => ?_
  have m := B.andT_holds ((hnf _ (h3.trans (h4.trans (h5.trans h6)))).1) (hr _ (Le.refl _)).1
  refine m.mono fun X c hX hc => ⟨hc.1, fun M => ?_⟩
  have lX := h6.trans (m.le.trans hX)
  rw [hc.2 M, (hr X (m.le.trans hX)).2 M, (hiv X (h4.trans (h5.trans lX))).2 M, (hck X lX).2 M]
  have hn := (hnf X (h3.trans (h4.trans (h5.trans lX)))).2 M
  have hfX := (hft X (h2.trans (h3.trans (h4.trans (h5.trans lX))))).2 M
  have hhsX := hhs X (h5.trans lX)
  refine and_congr ?_ (and_congr (by simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]) ⟨fun h cs hcs => ?_, fun h a ha => ?_⟩)
  · rw [← hfX]; simp [TermTable.Holds, hn, Val.toBool]
  · obtain ⟨y, hy, hcy⟩ := forall2_mem_left hhsX cs hcs
    exact (hcy.2 M).1 (h y hy)
  · obtain ⟨cs, hcs, hcy⟩ := forall2_mem_right hhsX a ha
    exact (hcy.2 M).2 (h cs hcs)

/-- What a step of the kind does to the state `S`, read off its terms: whether it takes place (ends in neither fault nor
notEnabled, `Outcome.taken`), and the state after it where it does. Where the step reaches its end the state is the
end's; a rejected command's is the state past one counter (`Step.haltState`); elsewhere it is Invalid, notEnabled, a
fault or a query, and the state stays. A response that breaks its query's ensures and a clock line the state does not
enable are notEnabled, so no run takes them. -/
def StepOut.after {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (S : SymState L v) :
    (inp : SymInput L v lf n) → StepOut L v lf inp.stepKind → B (Tm .bool × SymState L v)
  | .command .., .command o => do
    let rules ← B.allT (o.rules.map (·.2))
    let admitted ← B.andT o.callerOk (← B.andT rules o.decided.ok)
    let ensured ← B.allT (o.decided.ensures.map (·.2))
    let reached ← B.andT admitted ensured
    let rejected ← B.andT o.callerOk (← B.andT rules (← B.not o.decided.ok))
    let taken ← B.andT (← B.or (← B.not admitted) ensured) (← B.or (← B.not reached) (← o.finish.ok))
    let fresh ← B.ite rejected (← B.add S.fresh (← B.int 1)) S.fresh
    pure (taken, ← SymState.ite reached (o.finish.state S.now) { S with fresh })
  | .query .., .query _ => do pure (← tt, S)
  | .response .., .response o => do pure (← B.andT o.holds (← o.finish.ok), o.finish.state S.now)
  | .event .., .event o => do pure (← o.ok, o.state S.now)
  | .clock advance, .clock o => do
    pure (← B.andT (← o.taken) (← o.finish.ok), o.finish.state (← B.add S.now (← B.var _ advance)))
  | .timer .., .clock o => do pure (← B.andT (← o.taken) (← o.finish.ok), o.finish.state S.now)

section
variable (L : Layout) {P : List (AnySite T)} {v : ServiceV T} {n : Nat}

/-- Every name the input's terms carry was made below the counter `fresh` or is from outside (`Input.Valid`). -/
def SymInput.validT {lf : LayoutFacts v} (h : InputsCoded L lf) (fresh : Tm .int) : SymInput L v lf n → B (Tm .bool)
  | .command i caller payload => do
    B.andT (← atomsOf h.caller (.names fresh) (B.var _ caller)) (← atomsOf (h.command i) (.names fresh) (B.var _ payload))
  | .query .. | .clock .. | .timer .. => tt
  | .response k _ _ value => atomsOf (h.response k) (.names fresh) (B.var _ value)
  | .event i value => atomsOf (h.event i) (.names fresh) (B.var _ value)

/-- Every id the input's terms carry that the service made is the value of a position of `shown` whose condition
holds (`Input.Shown`). -/
def SymInput.knownT {lf : LayoutFacts v} (shown : List (Tm .bool × Tm (L.sort .id))) : SymInput L v lf n → B (Tm .bool)
  | .command i caller payload => do
    B.andT (← Smt.knownT L T shown v.caller (← B.var _ caller))
      (← Smt.knownT L T shown (v.commands.get i).payload (← B.var _ payload))
  | .query i caller payload => do
    B.andT (← Smt.knownT L T shown v.caller (← B.var _ caller))
      (← Smt.knownT L T shown (v.queries.get i).payload (← B.var _ payload))
  | .response k _ _ value => do
    Smt.knownT L T shown (responseTy lf.shapes[k].result lf.shapes[k].rejection) (← B.var _ value)
  | .event i value => do Smt.knownT L T shown (v.subscriptions.get i).event (← B.var _ value)
  | .timer j k => do Smt.knownT L T shown (v.machines.get j).key (← B.var _ k)
  | .clock _ => tt

end

/-- Each condition and-ed with none of the ones before it holding: the first that holds is the only one whose result
holds. -/
def firstPicks : List (Tm .bool) → Tm .bool → B (List (Tm .bool))
  | [], _ => pure []
  | p :: ps, before => do
    let here ← B.andT before p
    pure (here :: (← firstPicks ps (← B.andT before (← B.not p))))

/-- A kind a step of an unrolled run may take: its input, its step's terms, and whether the step takes it
(`selectsT`). -/
structure KindStep (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (n : Nat) where
  inp : SymInput L v lf n
  step : EncodedStep L v lf inp.stepKind
  picks : Tm .bool

/-- One step of an unrolled run: its selector, the states before and after, each kind it may take, with the kind's
terms, and the id positions its out lines show, each under the condition that the step takes the kind that shows it. -/
structure UnrollStep (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (n : Nat) where
  sel : Tm .int
  before : SymState L v
  after : SymState L v
  kinds : List (KindStep L v lf n)
  shows : List (Tm .bool × Tm (L.sort .id))

/-- Whether the selector `sel` takes the kind: it names the kind's input kind and the model is in the case the kind's
terms ask about (for a response, that its slot holds the request). -/
def selectsT {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (sel : Tm .int) (inp : SymInput L v lf n)
    (t : EncodedStep L v lf inp.stepKind) : B (Tm .bool) := do
  B.andT (← B.eq sel (← B.int inp.kind.pick)) (← t.out.case)

open TermTable in
/-- The selector takes the kind where it names the kind's input kind and the model is in the kind's case. -/
theorem selectsT_made {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} {sel : Tm .int}
    {inp : SymInput L v lf n} {t : EncodedStep L v lf inp.stepKind} {st : Interning} (hs : sel.Valid st.tab)
    (ht : t.out.Valid st.tab) :
    Made st (selectsT sel inp t st) fun X c => c.Valid X ∧ ∀ M, (X.Holds M c ↔
      X.den M sel.id = .int inp.kind.pick ∧ t.out.Hit X M) := by
  unfold selectsT
  refine Made.bind' (B.int_made _) fun k st1 h1 hk => ?_
  refine Made.bind' (B.eq_made (hs.le h1) (hk _ (Le.refl _)).1) fun e st2 h2 he => ?_
  refine Made.bind' (StepOut.case_made (ht.le (h1.trans h2))) fun c st3 h3 hc => ?_
  have m := B.andT_holds ((he _ h3).1) (hc _ (Le.refl _)).1
  refine m.mono fun X r hX hr => ⟨hr.1, fun M => ?_⟩
  have lX := m.le.trans hX
  rw [hr.2 M, (hc X lX).2 M]
  refine and_congr ?_ Iff.rfl
  have hk' := (hk X (h2.trans (h3.trans lX))).2 M
  simp only [TermTable.Holds, (he X (h3.trans lX)).2 M, hk', Val.toBool]
  exact val_beq_iff

open TermTable in
/-- The `i`th condition `firstPicks` builds holds where `before` and the `i`th of `ps` hold and none before it does. -/
theorem firstPicks_made : (ps : List (Tm .bool)) → (before : Tm .bool) → {st : Interning} →
    (∀ p ∈ ps, p.Valid st.tab) → before.Valid st.tab →
    Made st (firstPicks ps before st) fun X fs => fs.length = ps.length ∧ (∀ f ∈ fs, f.Valid X) ∧
      ∀ M i (hi : i < fs.length) (hp : i < ps.length), (X.Holds M fs[i] ↔
        X.Holds M before ∧ X.Holds M ps[i] ∧ ∀ j (hj : j < i), ¬ X.Holds M ps[j])
  | [], _, _, _, _ => Made.pure' fun _ _ => ⟨rfl, fun _ h => (nomatch h), fun _ _ hi => (nomatch hi)⟩
  | p :: ps, before, st, hps, hb => by
    show Made st ((do let here ← B.andT before p; pure (here :: (← firstPicks ps (← B.andT before (← B.not p))))) st) _
    have hp := hps p List.mem_cons_self
    refine Made.bind' (B.andT_holds hb hp) fun here st1 h1 hh => ?_
    refine Made.bind' (B.not_made (hp.le h1)) fun np st2 h2 hnp => ?_
    refine Made.bind' (B.andT_holds (hb.le (h1.trans h2)) (hnp _ (Le.refl _)).1) fun nb st3 h3 hnb => ?_
    have l3 := h1.trans (h2.trans h3)
    refine Made.bind' (firstPicks_made ps nb (fun q hq => (hps q (List.mem_cons_of_mem _ hq)).le l3)
      (hnb _ (Le.refl _)).1) fun fs st4 h4 hfs => Made.pure' fun X hX => ?_
    have hfs' := hfs X hX
    have hh' := hh X (h2.trans (h3.trans (h4.trans hX)))
    have hnb' := hnb X (h4.trans hX)
    have hnp' := (hnp X (h3.trans (h4.trans hX))).2
    refine ⟨by simp [hfs'.1], fun f hf => ?_, fun M i hi hpi => ?_⟩
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact hh'.1
      · exact hfs'.2.1 f hf
    · cases i with
      | zero => simp only [List.getElem_cons_zero]; rw [hh'.2 M]; simp
      | succ i =>
        simp only [List.getElem_cons_succ]
        rw [hfs'.2.2 M i (by simpa using hi) (by simpa using hpi), hnb'.2 M]
        have hn : X.Holds M np ↔ ¬ X.Holds M p := by simp [TermTable.Holds, hnp' M, Val.toBool]
        rw [hn]
        constructor
        · rintro ⟨⟨hb', hnp⟩, hq, hj⟩
          refine ⟨hb', hq, fun j hj' => ?_⟩
          cases j with
          | zero => exact hnp
          | succ j => exact hj j (by omega)
        · rintro ⟨hb', hq, hj⟩
          exact ⟨⟨hb', hj 0 (by omega)⟩, hq, fun j hj' => hj (j + 1) (by omega)⟩

/-- An unrolled run before its goal: the datatypes, the types and sorts of its constants, its assertions, its steps,
and the state its last step leaves (the initial state where it has none). -/
structure UnrollBase (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (n : Nat) where
  datatypes : List Datatype
  tys : List Ty
  vars : List SmtSort
  asserts : List (Tm .bool)
  steps : List (UnrollStep L v lf n)
  last : SymState L v

/-- What an unrolled step asserts of the step its taken kind makes, beside its encoding, from the step's terms and what
it does (`StepOut.after`): that it takes place, for a step of a run (`StepGoal.taken`), or that it breaks a target, for
search's break step (`breakT`). -/
abbrev StepGoal (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (n : Nat) :=
  (inp : SymInput L v lf n) → StepOut L v lf inp.stepKind → Tm .bool × SymState L v → B (Tm .bool)

def StepGoal.taken {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} : StepGoal L v lf n :=
  fun _ _ after => pure after.1

structure KindPart (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (n : Nat) where
  kind : KindStep L v lf n
  assert : Tm .bool
  after : SymState L v

structure StepPart (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (n : Nat) where
  tys : List Ty
  sorts : List SmtSort
  asserts : List (Tm .bool)
  step : UnrollStep L v lf n
  next : Nat

/-- What some steps add to an unrolled run: the types of their constants and their sorts, their assertions, the steps,
and the state the last step leaves (the state they start from where there is none). -/
structure UnrollPart (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (n : Nat) where
  tys : List Ty
  sorts : List SmtSort
  asserts : List (Tm .bool)
  steps : List (UnrollStep L v lf n)
  last : SymState L v

section
variable (L : Layout) (P : List (AnySite T)) (v : ServiceV T) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)

/-- What one input kind adds to a step of an unrolled run from `S` with the selector `sel`, after the steps whose out
lines show `shown`: the kind with the condition that it is the one taken, the assertion that where it is taken its step
from `S` holds with a well-formed input within the written bounds of valid names whose made ids are shown, stays within
the bounds and meets `goal`, and the state its step leaves. -/
def unrollKind (goal : StepGoal L v lf senv.nT) (S : SymState L v) (shown : List (Tm .bool × Tm (L.sort .id)))
    (sel : Tm .int) (inp : SymInput L v lf senv.nT) : B (KindPart L v lf senv.nT) := do
  let t ← encodeStep L P v senv S inp
  let picks ← selectsT sel inp t
  let wf ← inp.wfT senv.inputs
  let written ← inputT L inp
  let after ← t.out.after S inp
  let g ← goal inp t.out after
  let valid ← inp.validT L senv.inputs S.fresh
  let known ← inp.knownT L shown
  let holds ← B.andT wf (← B.andT written (← B.andT t.codes (← B.andT t.sites (← B.andT t.cond
    (← B.andT g (← B.andT valid known))))))
  pure ⟨⟨inp, t, picks⟩, ← B.or (← B.not picks) holds, after.2⟩

/-- One step of an unrolled run, step `i` (from 0) from `S` after steps whose out lines show `shown`, with its selector
at the constant `b`, then its kinds' inputs: the types of its constants, its assertions (each kind's, whose step meets
`goal`, then that one kind is taken), the step, and the constant after its last. The state after is the taken kind's (`S`
where none is, which the last assertion rules out), and so are the ids it shows. Responses are no kind of the first
step, since no request waits in the initial state. A step whose pick `p` is fixed encodes only the kinds of that
pick, with every kind's constants still declared, so its constants are the same whatever the pick. -/
def unrollOne (goal : StepGoal L v lf senv.nT) (S : SymState L v) (shown : List (Tm .bool × Tm (L.sort .id)))
    (i b : Nat) (p : Option (PickKind v)) : B (StepPart L v lf senv.nT) := do
  let sel : Tm .int ← B.var _ b
  let (inps, e) := placeKinds (unrollKinds v lf senv.nT (i != 0)) (b + 1)
  let oks ← (inps.filter fun inp => p.all (· == inp.kind)).mapM fun inp => unrollKind L P v senv goal S shown sel inp
  let S' ← oks.foldrM (fun x r => SymState.ite x.kind.picks x.after r) S
  let firsts ← firstPicks (oks.map (·.kind.picks)) (← tt)
  let shows ← (oks.zip firsts).flatMapM fun (x, g) => do guardIds (pure g) (← x.kind.step.out.shownT L x.kind.inp)
  let one ← B.anyT (oks.map (·.kind.picks))
  pure ⟨[.int] ++ inps.flatMap (·.tys), [.int] ++ inps.flatMap (·.sorts senv.inputs), oks.map (·.assert) ++ [one],
    ⟨sel, S, S', oks.map (·.kind), shows⟩, e⟩

/-- The steps of an unrolled run from step `i`, one per pick of `fs` (none: every kind), from `S` after steps whose out
lines show `shown`, with the first selector at the constant `b`. -/
def unrollSteps (S : SymState L v) (shown : List (Tm .bool × Tm (L.sort .id))) (i b : Nat) :
    List (Option (PickKind v)) → B (UnrollPart L v lf senv.nT)
  | [] => pure ⟨[], [], [], [], S⟩
  | p :: fs => do
    let o ← unrollOne L P v senv .taken S shown i b p
    let r ← unrollSteps o.step.after (shown ++ o.step.shows) (i + 1) o.next fs
    pure ⟨o.tys ++ r.tys, o.sorts ++ r.sorts, o.asserts ++ r.asserts, o.step :: r.steps, r.last⟩

/-- The constants a step part declares and the constant after them are its placed kinds', whatever the run. -/
theorem unrollOne_shape (goal : StepGoal L v lf senv.nT) (S : SymState L v) (shown : List (Tm .bool × Tm (L.sort .id)))
    (i b : Nat) (p : Option (PickKind v)) (st : Interning) :
    (unrollOne L P v senv goal S shown i b p st).1.tys =
        [.int] ++ (placeKinds (unrollKinds (L := L) v lf senv.nT (i != 0)) (b + 1)).1.flatMap (·.tys) ∧
      (unrollOne L P v senv goal S shown i b p st).1.sorts =
        [.int] ++ (placeKinds (unrollKinds (L := L) v lf senv.nT (i != 0)) (b + 1)).1.flatMap (·.sorts senv.inputs) ∧
      (unrollOne L P v senv goal S shown i b p st).1.next =
        (placeKinds (unrollKinds (L := L) v lf senv.nT (i != 0)) (b + 1)).2 := by
  rcases hp : placeKinds (unrollKinds (L := L) v lf senv.nT (i != 0)) (b + 1) with ⟨inps, e⟩
  simp only [unrollOne, B.run_bind, B.run_pure, hp]
  exact ⟨trivial, trivial, trivial⟩

theorem unrollOne_sorts (goal : StepGoal L v lf senv.nT) (S : SymState L v) (shown : List (Tm .bool × Tm (L.sort .id)))
    (i b : Nat) (p : Option (PickKind v)) (st : Interning) :
    (unrollOne L P v senv goal S shown i b p st).1.tys.mapM L.sort? =
      some (unrollOne L P v senv goal S shown i b p st).1.sorts := by
  rw [(unrollOne_shape L P v senv goal S shown i b p st).1, (unrollOne_shape L P v senv goal S shown i b p st).2.1,
    List.mapM_append, mapM_flatMap_some (SymInput.sorts_eq senv.inputs)]
  rfl

theorem unrollSteps_sorts : (fs : List (Option (PickKind v))) → (S : SymState L v) →
    (shown : List (Tm .bool × Tm (L.sort .id))) → (i b : Nat) → (st : Interning) →
    (unrollSteps L P v senv S shown i b fs st).1.tys.mapM L.sort? = some (unrollSteps L P v senv S shown i b fs st).1.sorts
  | [], _, _, _, _, _ => rfl
  | p :: fs, S, shown, i, b, st => by
    simp only [unrollSteps, B.run_bind, B.run_pure, List.mapM_append, unrollOne_sorts, unrollSteps_sorts fs]
    rfl

def initBase : UnrollBase L v lf senv.nT := ⟨senv.datatypes, [], [], [], [], senv.init⟩

def extendBase (U : UnrollBase L v lf senv.nT) (fs : List (Option (PickKind v))) : B (UnrollBase L v lf senv.nT) := do
  let r ← unrollSteps L P v senv U.last (U.steps.flatMap (·.shows)) U.steps.length U.tys.length fs
  pure ⟨U.datatypes, U.tys ++ r.tys, U.vars ++ r.sorts, U.asserts ++ r.asserts, U.steps ++ r.steps, r.last⟩

end

def UnrollStep.taken {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (X : TermTable) (M : SolverModel)
    (st : UnrollStep L v lf n) : Option (KindStep L v lf n) :=
  st.kinds.find? fun k => (X.denOf M k.picks.id).toBool

def UnrollStep.decode {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (X : TermTable) (M : SolverModel) (L : Layout)
    (hc : v.caller.isStructureFree T = true) (st : UnrollStep L v lf n) : Option (Input v) := do
  let k ← st.taken X M
  k.inp.decode M L hc

end Tazuna.Smt
