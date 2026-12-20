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
    {a b : PerMachine (fun m => Tm (L.sort m.table)) ms} → {st : TermTable} → c.Valid st →
    (∀ p ∈ a.toSigma, p.2.Valid st) → (∀ p ∈ b.toSigma, p.2.Valid st) →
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
theorem SymState.ite_made {c : Tm .bool} {a b : SymState L v} {st : TermTable} (hc : c.Valid st)
    (ha : a.Valid st) (hb : b.Valid st) :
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
theorem FinishOut.ok_made {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {fo : FinishOut L v lf} {st : TermTable}
    (hf : fo.Valid st) :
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

theorem FinishOut.state_valid {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {fo : FinishOut L v lf}
    {X : TermTable} (hf : fo.Valid X) {now : Tm .int} (hn : now.Valid X) : (fo.state now).Valid X :=
  ⟨hf.1.2.2.2.1.1, hn, hf.1.2.2.2.2, hf.1.2.2.2.1.2.2.1, hf.2.1, hf.1.2.2.2.1.2.1⟩

/-- What a step of the kind does to the state `S`, read off its terms: whether it takes place (ends in neither fault nor
notEnabled, `Outcome.taken`), and the state after it where it does. Where the step reaches its end the state is the
end's; a rejected command's is the state past one counter (`Step.haltState`); elsewhere it is Invalid, notEnabled, a
fault or a query, and the state stays. A response that breaks its query's ensures and a clock line the state does not
enable are notEnabled, so no run takes them. -/
def StepOut.after {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} {t : TermTable} (S : StateIn L v t) :
    (inp : SymInput L v lf n) → StepOutIn L v lf inp.stepKind t → Grown t (fun u => TmIn u .bool × StateIn L v u) :=
  fun inp o => match inp, o.val, o.valid with
  | .command .., .command o, ho =>
    (G.allT (o.rules.map (·.2)) fun a ha => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha; exact ho.2.1 p hp).bind fun h1 rules =>
    (G.andT rules ⟨o.decided.ok.id, ho.2.2.1.le h1⟩).bind fun h2 a1 =>
    (G.andT ⟨o.callerOk.id, ho.1.le (by le_chain)⟩ a1).bind fun h3 adm =>
    (G.allT (o.decided.ensures.map (·.2)) fun a ha => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha; exact (ho.2.2.2.2.1 p hp).le (by le_chain)).bind fun h4 ens =>
    (G.andT (adm.lift h4) ens).bind fun h5 rea =>
    (G.not ⟨o.decided.ok.id, ho.2.2.1.le (by le_chain)⟩).bind fun h6 nok =>
    (G.andT (rules.lift (by le_chain)) nok).bind fun h7 r1 =>
    (G.andT ⟨o.callerOk.id, ho.1.le (by le_chain)⟩ r1).bind fun h8 rej =>
    (G.not (adm.lift (by le_chain))).bind fun h9 nad =>
    (G.or nad (ens.lift (by le_chain))).bind fun h10 o1 =>
    (G.not (rea.lift (by le_chain))).bind fun h11 nre =>
    (B.grown _ (FinishOut.ok_made (ho.2.2.2.2.2.2.le (by le_chain)))).bind fun h12 fok =>
    (G.or (nre.lift h12) ⟨fok.val.id, (fok.holds _ (.refl _)).1⟩).bind fun h13 o2 =>
    (G.andT (o1.lift (by le_chain)) o2).bind fun h14 tk =>
    (G.int 1).bind fun h15 one =>
    (G.add ⟨S.val.fresh.id, S.valid.2.2.1.le (by le_chain)⟩ one).bind fun h16 sf =>
    (G.ite (rej.lift (by le_chain)) sf ⟨S.val.fresh.id, S.valid.2.2.1.le (by le_chain)⟩).bind fun h17 fr =>
    have l17 : t.Le _ := by le_chain
    (B.grown _ (SymState.ite_made (b := { S.val with fresh := fr.tm }) (rea.lift (by le_chain)).valid
      (FinishOut.state_valid (ho.2.2.2.2.2.2.le l17) (S.valid.2.1.le l17))
      ⟨S.valid.1.le l17, S.valid.2.1.le l17, fr.valid, S.valid.2.2.2.1.le l17, S.valid.2.2.2.2.1.le l17,
        fun p hp => (S.valid.2.2.2.2.2 p hp).le l17⟩)).bind fun h18 S' =>
    .pure (tk.lift (by le_chain), ⟨S'.val, (S'.holds _ (.refl _)).1⟩)
  | .query .., .query _, _ => (G.lit true).bind fun h1 c => .pure (c, ⟨S.val, S.valid.le h1⟩)
  | .response .., .response o, ho =>
    (B.grown _ (FinishOut.ok_made ho.2.2)).bind fun h1 fok =>
    (G.andT ⟨o.holds.id, ho.2.1.le h1⟩ ⟨fok.val.id, (fok.holds _ (.refl _)).1⟩).bind fun h2 c =>
    .pure (c, ⟨o.finish.state S.val.now, FinishOut.state_valid (ho.2.2.le (h1.trans h2)) (S.valid.2.1.le (h1.trans h2))⟩)
  | .event .., .event o, ho =>
    (B.grown _ (FinishOut.ok_made ho)).bind fun h1 fok =>
    .pure (⟨fok.val.id, (fok.holds _ (.refl _)).1⟩, ⟨o.state S.val.now, FinishOut.state_valid (ho.le h1) (S.valid.2.1.le h1)⟩)
  | .clock advance, .clock o, ho =>
    (B.grown o.taken (B.andT_holds ho.1 ho.2.1)).bind fun h1 tk =>
    (B.grown _ (FinishOut.ok_made (ho.2.2.le h1))).bind fun h2 fok =>
    (G.andT ⟨tk.val.id, (tk.holds _ h2).1⟩ ⟨fok.val.id, (fok.holds _ (.refl _)).1⟩).bind fun h3 c =>
    (G.var .int advance).bind fun h4 av =>
    (G.add ⟨S.val.now.id, S.valid.2.1.le (by le_chain)⟩ av).bind fun h5 nw =>
    .pure (c.lift (h4.trans h5), ⟨o.finish.state nw.tm, FinishOut.state_valid (ho.2.2.le (by le_chain)) nw.valid⟩)
  | .timer .., .clock o, ho =>
    (B.grown o.taken (B.andT_holds ho.1 ho.2.1)).bind fun h1 tk =>
    (B.grown _ (FinishOut.ok_made (ho.2.2.le h1))).bind fun h2 fok =>
    (G.andT ⟨tk.val.id, (tk.holds _ h2).1⟩ ⟨fok.val.id, (fok.holds _ (.refl _)).1⟩).bind fun h3 c =>
    .pure (c, ⟨o.finish.state S.val.now, FinishOut.state_valid (ho.2.2.le (by le_chain)) (S.valid.2.1.le (by le_chain))⟩)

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

/-- Whether the selector `sel` takes the kind of `inp`, whose step has the terms `o`: it names the kind and the model
is in the case the terms ask about (for a response, that its slot holds the request). -/
def selectsT {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} {t : TermTable} (sel : TmIn t .int)
    (inp : SymInput L v lf n) (o : StepOutIn L v lf inp.stepKind t) : Grown t (TmIn · .bool) :=
  (G.int inp.kind.pick).bind fun h1 k =>
  (G.eq (sel.lift h1) k).bind fun h2 e =>
  (StepOutIn.case ⟨o.val, o.valid.le (h1.trans h2)⟩).bind fun h3 c =>
  G.andT (e.lift h3) c

open TermTable in
/-- The selector takes the kind where it names the kind's input kind and the model is in the kind's case. -/
theorem selectsT_keeps {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} {t : TermTable} (sel : TmIn t .int)
    (inp : SymInput L v lf n) (o : StepOutIn L v lf inp.stepKind t) :
    (selectsT sel inp o).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔
      X.den M sel.id = .int inp.kind.pick ∧ o.val.Hit X M) := by
  unfold selectsT
  refine Grown.Keeps.bind (Q' := fun X c => ∀ M, X.den M c.id = .int inp.kind.pick)
    (fun X hX M => (TmIn.den_at _ hX M).trans (G.int_den _ M)) fun h1 k hk => ?_
  refine Grown.Keeps.bind (Q' := fun X c => ∀ M, X.den M c.id = .bool (X.den M sel.id == X.den M k.id))
    (fun X hX M => by
      have l := (G.eq (sel.lift h1) k).le.trans hX
      rw [TmIn.den_at _ hX M, Grown.val_den, G.eq_den, TmIn.den_lift, ← TmIn.den_at sel (h1.trans l),
        ← TmIn.den_at k l]) fun h2 e he => ?_
  refine Grown.Keeps.bind (StepOutIn.case_keeps _) fun h3 c hc => ?_
  refine (G.andT_holds _ _).mono fun X hX hr M => ?_
  have lX := (G.andT _ _).le.trans hX
  rw [hr M, TmIn.lift_tm, hc X lX M]
  refine and_congr ?_ Iff.rfl
  simp only [TermTable.Holds, TmIn.tm, he X (h3.trans lX) M, hk X (h2.trans (h3.trans lX)) M, Val.toBool]
  exact val_beq_iff

/-- Each of `ps` and-ed with `before` and with none of the ones before it holding: the first that holds is the only
one whose condition holds. -/
def firstPicks : (ps : List (Tm .bool)) → {t : TermTable} → (∀ p ∈ ps, p.Valid t) → TmIn t .bool → Grown t GoalsIn
  | [], _, _, _ => .pure ⟨[], nofun⟩
  | p :: ps, _, hps, before =>
    (G.andT before ⟨p.id, hps p (.head _)⟩).bind fun h1 here =>
    (G.not ⟨p.id, (hps p (.head _)).le h1⟩).bind fun h2 np =>
    (G.andT (before.lift (h1.trans h2)) np).bind fun h3 nb =>
    (firstPicks ps (fun q hq => (hps q (.tail _ hq)).le (h1.trans (h2.trans h3))) nb).bind fun h4 fs =>
    .pure ⟨(here.lift (h2.trans (h3.trans h4))).tm :: fs.ids, fun f hf => (List.mem_cons.1 hf).elim
      (fun e => e ▸ (here.lift (h2.trans (h3.trans h4))).valid) (fs.valid f)⟩

open TermTable in
/-- The `i`th condition `firstPicks` builds holds where `before` and the `i`th of `ps` hold and none before it does. -/
theorem firstPicks_keeps : (ps : List (Tm .bool)) → {t : TermTable} → (hps : ∀ p ∈ ps, p.Valid t) →
    (before : TmIn t .bool) →
    (firstPicks ps hps before).Keeps fun X fs => fs.ids.length = ps.length ∧
      ∀ M i (hi : i < fs.ids.length) (hp : i < ps.length), (X.Holds M fs.ids[i] ↔
        X.Holds M before.tm ∧ X.Holds M ps[i] ∧ ∀ j (hj : j < i), ¬ X.Holds M ps[j])
  | [], _, _, _ => fun _ _ => ⟨rfl, fun _ _ hi => (nomatch hi)⟩
  | p :: ps, t, hps, before => by
    unfold firstPicks
    refine Grown.Keeps.bind (G.andT_holds _ _) fun h1 here hh => ?_
    refine Grown.Keeps.bind (G.not_holds _) fun h2 np hnp => ?_
    refine Grown.Keeps.bind (G.andT_holds _ _) fun h3 nb hnb => ?_
    refine Grown.Keeps.bind (firstPicks_keeps ps _ nb) fun h4 fs hfs => ?_
    intro X hX
    dsimp only [Grown.pure]
    have hfs' := hfs X hX
    have hh' := hh X (h2.trans (h3.trans (h4.trans hX)))
    have hnb' := hnb X (h4.trans hX)
    have hnp' := hnp X (h3.trans (h4.trans hX))
    refine ⟨by simp [hfs'.1], fun M i hi hpi => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, TmIn.lift_tm]
      rw [hh' M]
      simp only [TmIn.tm_mk]
      exact ⟨fun h => ⟨h.1, h.2, fun j hj => absurd hj (Nat.not_lt_zero j)⟩, fun h => ⟨h.1, h.2.1⟩⟩
    | succ i =>
      simp only [List.getElem_cons_succ]
      rw [hfs'.2 M i (by simpa using hi) (by simpa using hpi), hnb' M, hnp' M]
      simp only [TmIn.lift_tm, TmIn.tm_mk]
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

def initBase : UnrollBase L v lf senv.nT := ⟨senv.datatypes, [], [], [], [], senv.init⟩

end

def UnrollStep.taken {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (X : TermTable) (M : SolverModel)
    (st : UnrollStep L v lf n) : Option (KindStep L v lf n) :=
  st.kinds.find? fun k => (X.denOf M k.picks.id).toBool

def UnrollStep.decode {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (X : TermTable) (M : SolverModel) (L : Layout)
    (hc : v.caller.isStructureFree T = true) (st : UnrollStep L v lf n) : Option (Input v) := do
  let k ← st.taken X M
  k.inp.decode M L hc

end Tazuna.Smt
