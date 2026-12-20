import Tazuna.Smt.DecodeTotal
import Tazuna.Smt.UnrollSorts
import Tazuna.Smt.Cover

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir


section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

theorem relV_up_down {t : Ty} (h h' : t.isStructureFree T = true) {x : t.den T} {w : Val} (hx : RelV L t x w) :
    RelV (T := T) L t (Ty.up t h' (Ty.down t h x)) w := by
  have e : Ty.up t h' (Ty.down t h x) = x := Ty.up_down t h x
  rw [e]; exact hx

open TermTable in
/-- The names check of a value read from variable `k`: where `fresh` is `N` and the value decodes, it holds exactly
where every name the value carries is below `N` or from outside. -/
theorem names_var_made {t : Ty} (h : TyCoded L T t) (hd : t.isStructureFree T = true) {fresh : Tm .int} (k : Nat)
    {st : TermTable} (hf : fresh.Valid st) :
    Made st (atomsOf h (.names fresh) (B.var _ k) st) fun X c => c.Valid X ∧ ∀ M (N : Nat) (y : t.den T),
      X.den M fresh.id = .int (N : Int) → decodeV L t (M.vars k) = some y →
      (X.Holds M c ↔ ∀ P : PartialBijection, P.Fixes N → Ty.rel0 P t (Ty.down t hd y) (Ty.down t hd y)) := by
  have hcomp := Ty.comparable_of_sorted t (sorted_of_embeddable t h.2.1) hd
  exact (atomsOf_made h _ _ (namesT_made t hcomp (fun _ _ => B.var_made _ k) hf)).mono fun X c _ hc =>
    ⟨hc.1, fun M N y hN hy => (names_rel0 hcomp hc hN (relV_up_down hd _ (decode_rel t _ y hy))).trans
      ⟨fun h' _ hP => Ty.self_of_below hP t hcomp h', fun h' => h' _ (PartialBijection.below_fixes N)⟩⟩

theorem ids_known_down {t : Ty} (hd : t.isStructureFree T = true) (y : t.den T) {K : IdV → Prop} :
    (∀ i ∈ idsV t y, K i) ↔ ∀ i ∈ Ir.idsOf t (Ty.down t hd y), K i :=
  ⟨fun h' i hi => h' i ((idsOf_down hd y i).1 hi), fun h' i hi => h' i ((idsOf_down hd y i).2 hi)⟩

open TermTable in
/-- The known check of a value read from variable `k`: where `shown` is exactly `seen` and the value decodes, it holds
exactly where every id the value carries is known. -/
theorem known_var_made {shown : List (Tm .bool × Tm (L.sort .id))} {t : Ty} (hd : t.isStructureFree T = true)
    (k : Nat) {st : TermTable} (hs : PairsValid st shown) :
    Made st ((do Smt.knownT L T shown t (← B.var _ k) : B (Tm .bool)) st) fun X c => c.Valid X ∧ ∀ M seen (y : t.den T),
      IdsExact (T := T) X M L shown seen → decodeV L t (M.vars k) = some y →
      (X.Holds M c ↔ ∀ i ∈ Ir.idsOf t (Ty.down t hd y), i.Known seen) :=
  Made.bind' (B.var_made _ k) fun x st1 h1 hx => by
    have hm := knownT_iff (T := T) (hs.le h1) (hx _ (Le.refl _)).1
    refine hm.mono fun X c hX hc => ⟨hc.1, fun M seen y hsn hy => ?_⟩
    refine (hc.2 M seen y hsn ?_).trans (ids_known_down hd y)
    rw [(hx X (hm.le.trans hX)).2 M]; exact decode_rel t _ y hy

section
variable {lf : LayoutFacts v} {n : Nat}
open TermTable

/-- The validity check of an input: where the counter `fresh` is the state's and the input decodes, it holds exactly
where the input is valid in the state (`Input.Valid`). -/
theorem SymInput.validT_made (h : InputsCoded L lf) {hc : v.caller.isStructureFree T = true}
    (inp : SymInput L v lf n) {fresh : Tm .int} {st : TermTable} (hf : fresh.Valid st) :
    Made st (inp.validT L h fresh st) fun X c => c.Valid X ∧ ∀ M (s : State v) x,
      X.den M fresh.id = .int (s.fresh : Int) → inp.decode M L hc = some x → (X.Holds M c ↔ x.Valid s) := by
  cases inp with
  | command i caller payload =>
    refine Made.bind' (names_var_made h.caller hc caller hf) fun a st1 h1 ha => ?_
    refine Made.bind' (names_var_made (h.command i) (v.commands.get i).payload_isStructureFree payload (hf.le h1))
      fun b st2 h2 hb => ?_
    have hm := B.andT_holds (ha _ h2).1 (hb _ (Le.refl _)).1
    refine hm.mono fun X c hX hcX => ⟨hcX.1, fun M s x hN hx => ?_⟩
    obtain ⟨y1, hy1, hx⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨y2, hy2, rfl⟩ := Option.map_eq_some_iff.1 hx
    rw [hcX.2 M, (ha X (h2.trans (hm.le.trans hX))).2 M _ y1 hN hy1, (hb X (hm.le.trans hX)).2 M _ y2 hN hy2]
    exact ⟨fun ⟨p, q⟩ P hP => ⟨p P hP, q P hP⟩, fun r => ⟨fun P hP => (r P hP).1, fun P hP => (r P hP).2⟩⟩
  | query _ _ _ | clock _ | timer _ _ =>
    exact (tt_made (st := st)).mono fun X c _ hc => ⟨hc.1, fun M s x _ hx => iff_of_true
      (by simp [TermTable.Holds, hc.2 M, Val.toBool]) (by
        simp only [SymInput.decode] at hx
        first
        | (obtain ⟨_, -, hx⟩ := Option.bind_eq_some_iff.1 hx; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hx; trivial)
        | (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hx; trivial))⟩
  | response k j to value =>
    refine (names_var_made (h.response k) lf.shapes[k].response_isStructureFree value hf).mono
      fun X c _ hcX => ⟨hcX.1, fun M s x hN hx => ?_⟩
    simp only [SymInput.decode, decodeResponse, lf.shapes[k].response_isStructureFree, dite_true] at hx
    obtain ⟨_, -, hx⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact hcX.2 M _ y hN hy
  | event i value =>
    refine (names_var_made (h.event i) (v.subscriptions.get i).event_isStructureFree value hf).mono
      fun X c _ hcX => ⟨hcX.1, fun M s x hN hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact hcX.2 M _ y hN hy

/-- The known check of an input: where `shown` is exactly `seen` and the input decodes, it holds exactly where every id
the input carries is known (the second half of `Input.Shown`). -/
theorem SymInput.knownT_made {hc : v.caller.isStructureFree T = true} (inp : SymInput L v lf n)
    {shown : List (Tm .bool × Tm (L.sort .id))} {st : TermTable} (hs : PairsValid st shown) :
    Made st (inp.knownT L shown st) fun X c => c.Valid X ∧ ∀ M seen x, IdsExact (T := T) X M L shown seen →
      inp.decode M L hc = some x → (X.Holds M c ↔ ∀ i ∈ x.ids, i.Known seen) := by
  have two : ∀ {t₁ t₂ : Ty} (hd₁ : t₁.isStructureFree T = true) (hd₂ : t₂.isStructureFree T = true) (k₁ k₂ : Nat),
      Made st ((do B.andT (← Smt.knownT L T shown t₁ (← B.var _ k₁)) (← Smt.knownT L T shown t₂ (← B.var _ k₂)) :
        B (Tm .bool)) st) fun X c => c.Valid X ∧ ∀ M seen (y₁ : t₁.den T) (y₂ : t₂.den T),
        IdsExact (T := T) X M L shown seen → decodeV L t₁ (M.vars k₁) = some y₁ →
        decodeV L t₂ (M.vars k₂) = some y₂ → (X.Holds M c ↔ ∀ i ∈ Ir.idsOf t₁ (Ty.down t₁ hd₁ y₁) ++
          Ir.idsOf t₂ (Ty.down t₂ hd₂ y₂), i.Known seen) := fun hd₁ hd₂ k₁ k₂ => by
    refine Made.bind' (B.var_made _ k₁) fun a st1 h1 ha => ?_
    refine Made.bind' (knownT_iff (T := T) (hs.le h1) (ha _ (Le.refl _)).1) fun c1 st2 h2 hc1 => ?_
    refine Made.bind' (B.var_made _ k₂) fun b st3 h3 hb => ?_
    refine Made.bind' (knownT_iff (T := T) (hs.le (h1.trans (h2.trans h3))) (hb _ (Le.refl _)).1)
      fun c2 st4 h4 hc2 => ?_
    have hm := B.andT_holds ((hc1 _ (h3.trans h4)).1) (hc2 _ (Le.refl _)).1
    refine hm.mono fun X c hX hcX => ⟨hcX.1, fun M seen y₁ y₂ hsn hy₁ hy₂ => ?_⟩
    have l := hm.le.trans hX
    rw [hcX.2 M, (hc1 X (h3.trans (h4.trans l))).2 M seen y₁ hsn
        (by rw [(ha X (h2.trans (h3.trans (h4.trans l)))).2 M]; exact decode_rel _ _ y₁ hy₁),
      (hc2 X l).2 M seen y₂ hsn (by rw [(hb X (h4.trans l)).2 M]; exact decode_rel _ _ y₂ hy₂),
      ids_known_down hd₁ y₁, ids_known_down hd₂ y₂]
    simp only [List.mem_append]
    exact ⟨fun ⟨p, q⟩ i hi => hi.elim (p i) (q i), fun r => ⟨fun i hi => r i (.inl hi), fun i hi => r i (.inr hi)⟩⟩
  cases inp with
  | command i caller payload =>
    refine (two hc (v.commands.get i).payload_isStructureFree caller payload).mono
      fun X c _ hcX => ⟨hcX.1, fun M seen x hsn hx => ?_⟩
    obtain ⟨y1, hy1, hx⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨y2, hy2, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact hcX.2 M seen y1 y2 hsn hy1 hy2
  | query i caller payload =>
    refine (two hc (v.queries.get i).payload_isStructureFree caller payload).mono
      fun X c _ hcX => ⟨hcX.1, fun M seen x hsn hx => ?_⟩
    obtain ⟨y1, hy1, hx⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨y2, hy2, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact hcX.2 M seen y1 y2 hsn hy1 hy2
  | response k j to value =>
    refine (known_var_made lf.shapes[k].response_isStructureFree value hs).mono
      fun X c _ hcX => ⟨hcX.1, fun M seen x hsn hx => ?_⟩
    simp only [SymInput.decode, decodeResponse, lf.shapes[k].response_isStructureFree, dite_true] at hx
    obtain ⟨_, -, hx⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact hcX.2 M seen y hsn hy
  | event i value =>
    refine (known_var_made (v.subscriptions.get i).event_isStructureFree value hs).mono
      fun X c _ hcX => ⟨hcX.1, fun M seen x hsn hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact hcX.2 M seen y hsn hy
  | timer j k =>
    refine (known_var_made (v.machines.get j).key_isStructureFree k hs).mono
      fun X c _ hcX => ⟨hcX.1, fun M seen x hsn hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact hcX.2 M seen y hsn hy
  | clock a =>
    exact (tt_made (st := st)).mono fun X c _ hc => ⟨hc.1, fun M seen x _ hx => iff_of_true
      (by simp [TermTable.Holds, hc.2 M, Val.toBool]) (by
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hx; nofun)⟩

end

section
variable {lf : LayoutFacts v}
open TermTable

theorem B.or_holds {st : TermTable} {a b : Tm .bool} (ha : a.Valid st) (hb : b.Valid st) :
    Made st (B.or a b st) fun X r => r.Valid X ∧ ∀ M, (X.Holds M r ↔ X.Holds M a ∨ X.Holds M b) :=
  (B.or_made ha hb).mono fun _ _ _ h => ⟨h.1, fun M => by simp [TermTable.Holds, h.2 M, Val.toBool]⟩

theorem B.not_holds {st : TermTable} {a : Tm .bool} (ha : a.Valid st) :
    Made st (B.not a st) fun X r => r.Valid X ∧ ∀ M, (X.Holds M r ↔ ¬ X.Holds M a) :=
  (B.not_made ha).mono fun _ _ _ h => ⟨h.1, fun M => by simp [TermTable.Holds, h.2 M, Val.toBool]⟩

/-- Where a finish is the step's, a condition that means its ok (`FinishOut.ok_made`) holds exactly where the step is
taken, and then the state read off at the step's time `now` is the step's. -/
theorem finished_after {X : TermTable} {M : SolverModel} {fo : FinishOut L v lf} {s0 : State v} {a : Step.Acc v}
    {r : Stepped v} (hf : Finished X M L lf fo s0 a r) {now : Tm .int} (hnow : X.den M now.id = .int a.state.now)
    {c : Tm .bool} (hc : X.Holds M c ↔ ¬ (X.Holds M fo.settle.terms.fault ∨ X.Holds M fo.settle.over) ∧
      (∀ p ∈ fo.invariants, X.Holds M p.2) ∧ ∀ cs ∈ fo.checks.toList, instBroken X M cs = []) :
    (X.Holds M c ↔ r.outcome.taken = true) ∧ (X.Holds M c → StateRel X M L lf (fo.state now) r.state) := by
  obtain ⟨hF, hm⟩ := hf
  have hok : X.Holds M c ↔ (fo.settle.fault? X M).isSome = false ∧ brokenIn X M fo.invariants = [] ∧
      checksBroken X M v.machines fo.checks = [] := by
    rw [hc, brokenIn_nil, checksBroken_nil, ← hF]
    simp [TermTable.Holds]
  cases hfo : fo.settle.fault? X M with
  | some f =>
    rw [hfo] at hm
    subst hm
    have hn : ¬ X.Holds M c := fun h => by have := (hok.1 h).1; rw [hfo] at this; cases this
    exact ⟨⟨fun h => absurd h hn, fun h => by simp [Outcome.taken] at h⟩, fun h => absurd h hn⟩
  | none =>
    rw [hfo] at hm
    simp only at hm
    split at hm
    · rename_i _ _ hl
      subst hm
      have hn : ¬ X.Holds M c := fun h => by
        obtain ⟨-, h1, h2⟩ := hok.1 h
        rw [h1, h2] at hl
        cases hl
      exact ⟨⟨fun h => absurd h hn, fun h => by simp [Outcome.taken] at h⟩, fun h => absurd h hn⟩
    · rename_i hl
      obtain ⟨e, he⟩ := hm
      have hok' : X.Holds M c := hok.2 ⟨by rw [hfo]; rfl,
        by simpa only [List.append_eq_nil_iff, List.map_eq_nil_iff] using hl⟩
      obtain ⟨hw, hr, hdata, hms, hfr, hni, hpend, -, -, -, -⟩ := he
      subst hr
      exact ⟨⟨fun _ => by simp [EndVals.result, Outcome.taken], fun _ => hok'⟩,
        fun _ => ⟨hdata, hnow, hfr, hni, hpend, hms⟩⟩

end

section
variable {lf : LayoutFacts v}
open TermTable

/-- What the pair `a` claims of the step of the kind from `S` with terms `o` (`StepOut.after_keeps`): where `S` is the
state, the input decodes and the terms are the step's, the first holds exactly where the step is taken, and then the
second is the state after. -/
def AfterMeans [Runnable v] {n : Nat} (X : TermTable) (hc : v.caller.isStructureFree T = true) (S : SymState L v)
    (inp : SymInput L v lf n) (o : StepOut L v lf inp.stepKind) (a : Tm .bool × SymState L v) : Prop :=
  ∀ M s x, StateRel X M L lf S s → inp.decode M L hc = some x →
    o.Rel X M L lf s x (step v s x) → (X.Holds M a.1 ↔ (step v s x).outcome.taken = true) ∧
      (X.Holds M a.1 → StateRel X M L lf a.2 (step v s x).state)

/-- What a step of the kind does, read off its terms (`StepOut.after`). -/
theorem StepOut.after_keeps [Runnable v] {n : Nat} (hc : v.caller.isStructureFree T = true) {t : TermTable}
    (S : StateIn L v t) (inp : SymInput L v lf n) (o : StepOutIn L v lf inp.stepKind t) :
    (StepOut.after S inp o).Keeps fun X a => AfterMeans X hc S.val inp o.val (a.1.tm, a.2.val) := by
  obtain ⟨o, ho⟩ := o
  cases inp with
  | command i sc si =>
    cases o with
    | command o =>
      unfold StepOut.after
      refine Grown.Keeps.bind (G.allT_holds _ _) fun h1 rules hru => ?_
      refine Grown.Keeps.bind (G.andT_holds _ _) fun h2 a1 ha1 => ?_
      refine Grown.Keeps.bind (G.andT_holds _ _) fun h3 adm hadm => ?_
      refine Grown.Keeps.bind (G.allT_holds _ _) fun h4 ens hens => ?_
      refine Grown.Keeps.bind (G.andT_holds _ _) fun h5 rea hrea => ?_
      refine Grown.Keeps.bind (G.not_holds _) fun h6 nok hnok => ?_
      refine Grown.Keeps.bind (G.andT_holds _ _) fun h7 r1 hr1 => ?_
      refine Grown.Keeps.bind (G.andT_holds _ _) fun h8 rej hrej => ?_
      refine Grown.Keeps.bind (G.not_holds _) fun h9 nad hnad => ?_
      refine Grown.Keeps.bind (G.or_holds _ _) fun h10 o1 ho1 => ?_
      refine Grown.Keeps.bind (G.not_holds _) fun h11 nre hnre => ?_
      refine Grown.Keeps.bind (B.grown_keeps _ _) fun h12 fok hfok => ?_
      refine Grown.Keeps.bind (G.or_holds _ _) fun h13 o2 ho2 => ?_
      refine Grown.Keeps.bind (G.andT_holds _ _) fun h14 tk htk => ?_
      refine Grown.Keeps.bind (Q' := fun X c => ∀ M, X.den M c.id = .int 1)
        (fun X hX M => (TmIn.den_at _ hX M).trans (G.int_den _ M)) fun h15 one hone => ?_
      refine Grown.Keeps.bind (G.add_keeps _ _) fun h16 sf hsf => ?_
      refine Grown.Keeps.bind (Q' := fun X c => ∀ M, X.den M c.id =
          if (X.den M rej.id).toBool then X.den M sf.id else X.den M S.val.fresh.id)
        (fun X hX M => G.ite_den_at _ _ _ hX M) fun h17 fr hfr => ?_
      refine Grown.Keeps.bind (B.grown_keeps _ _) fun h18 S' hS' => ?_
      intro X hX
      dsimp only [Grown.pure, TmIn.lift_tm]
      have hru' := hru X (by le_chain)
      have ha1' := ha1 X (by le_chain)
      have hadm' := hadm X (by le_chain)
      have hens' := hens X (by le_chain)
      have hrea' := hrea X (by le_chain)
      have hnok' := hnok X (by le_chain)
      have hr1' := hr1 X (by le_chain)
      have hrej' := hrej X (by le_chain)
      have hnad' := hnad X (by le_chain)
      have ho1' := ho1 X (by le_chain)
      have hnre' := hnre X (by le_chain)
      have hfok' := (hfok X (by le_chain)).2
      have ho2' := ho2 X (by le_chain)
      have htk' := htk X (by le_chain)
      have hone' := hone X (by le_chain)
      have hsf' := hsf X (by le_chain)
      have hfr' := hfr X (by le_chain)
      simp only [TmIn.lift_tm, TmIn.tm_mk] at ha1' hadm' hrea' hnok' hr1' hrej' hnad' ho1' hnre' ho2' htk' hsf'
      intro M s x hR hx hrel
      obtain ⟨caller, payload, rfl, -, -⟩ := decode_command hx
      generalize step v s _ = r at hrel ⊢
      simp only [StepOut.Rel, CommandOut.Rel] at hrel
      have eru : X.Holds M rules.tm ↔ brokenIn X M o.rules = [] := by
        rw [hru' M, brokenIn_nil]; simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      have een : X.Holds M ens.tm ↔ brokenIn X M o.decided.ensures = [] := by
        rw [hens' M, brokenIn_nil]; simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      have eadm : X.Holds M adm.tm ↔ X.Holds M o.callerOk ∧ brokenIn X M o.rules = [] ∧ X.Holds M o.decided.ok := by
        rw [hadm' M, ha1' M, eru]
      have erea : X.Holds M rea.tm ↔ (X.Holds M o.callerOk ∧ brokenIn X M o.rules = [] ∧ X.Holds M o.decided.ok) ∧
          brokenIn X M o.decided.ensures = [] := by
        rw [hrea' M, eadm, een]
      have erej : X.Holds M rej.tm ↔ X.Holds M o.callerOk ∧ brokenIn X M o.rules = [] ∧ ¬ X.Holds M o.decided.ok := by
        rw [hrej' M, hr1' M, eru, hnok' M]
      have etk : X.Holds M tk.tm ↔ (¬ (X.Holds M o.callerOk ∧ brokenIn X M o.rules = [] ∧ X.Holds M o.decided.ok) ∨
          brokenIn X M o.decided.ensures = []) ∧
          (¬ ((X.Holds M o.callerOk ∧ brokenIn X M o.rules = [] ∧ X.Holds M o.decided.ok) ∧
            brokenIn X M o.decided.ensures = []) ∨ X.Holds M fok.val) := by
        rw [htk' M, ho1' M, ho2' M, hnad' M, hnre' M, eadm, erea, een]
      have efok := hfok' M
      have hSx : (X.Holds M rej.tm → StateRel X M L lf { S.val with fresh := fr.tm } { s with fresh := s.fresh + 1 }) ∧
          (¬ X.Holds M rej.tm → StateRel X M L lf { S.val with fresh := fr.tm } s) := by
        refine ⟨fun h => ⟨hR.data, hR.now, ?_, hR.nextId, hR.pending, hR.machines⟩,
          fun h => ⟨hR.data, hR.now, ?_, hR.nextId, hR.pending, hR.machines⟩⟩
        · show X.den M fr.id = _
          rw [hfr' M, show (X.den M rej.id).toBool = true from h]
          simp only [↓reduceIte]
          rw [hsf' M, hone' M, hR.fresh]
          simp [Val.toInt]
        · show X.den M fr.id = _
          rw [hfr' M, show (X.den M rej.id).toBool = false from Bool.eq_false_iff.2 h]
          exact hR.fresh
      have hS'M := fun s' => (hS' X hX).2 lf M s'
      rw [etk]
      split at hrel
      · rename_i hcall
        split at hrel
        · rename_i m ms hr
          subst hrel
          have hnR : ¬ brokenIn X M o.rules = [] := by rw [hr]; simp
          exact ⟨iff_of_true ⟨.inl fun h => hnR h.2.1, .inl fun h => hnR h.1.2.1⟩ rfl,
            fun _ => (hS'M s).2 (fun h => hnR (erea.1 h).1.2.1) (hSx.2 fun h => hnR (erej.1 h).2.1)⟩
        · rename_i hr
          split at hrel
          · rename_i hok
            split at hrel
            · rename_i m ms he
              subst hrel
              have hnE : ¬ brokenIn X M o.decided.ensures = [] := by rw [he]; simp
              exact ⟨iff_of_false (fun h => h.1.elim (fun h' => h' ⟨hcall, hr, hok⟩) hnE) (by simp [Outcome.taken]),
                fun h => (h.1.elim (fun h' => h' ⟨hcall, hr, hok⟩) hnE).elim⟩
            · rename_i he
              have fin := finished_after hrel (now := S.val.now) hR.now efok
              exact ⟨⟨fun h => fin.1.1 (h.2.resolve_left fun h' => h' ⟨⟨hcall, hr, hok⟩, he⟩),
                fun h => ⟨.inr he, .inr (fin.1.2 h)⟩⟩,
                fun h => (hS'M _).1 (erea.2 ⟨⟨hcall, hr, hok⟩, he⟩)
                  (fin.2 (h.2.resolve_left fun h' => h' ⟨⟨hcall, hr, hok⟩, he⟩))⟩
          · rename_i hok
            obtain ⟨hst, j, hj, -⟩ := hrel
            refine ⟨iff_of_true ⟨.inl fun h => hok h.2.2, .inl fun h => hok h.1.2.2⟩ (by rw [hj]; rfl),
              fun _ => ?_⟩
            rw [hst]
            exact (hS'M _).2 (fun h => hok (erea.1 h).1.2.2) (hSx.1 (erej.2 ⟨hcall, hr, hok⟩))
      · rename_i hcall
        subst hrel
        exact ⟨iff_of_true ⟨.inl fun h => hcall h.1, .inl fun h => hcall h.1.1⟩ rfl,
          fun _ => (hS'M s).2 (fun h => hcall (erea.1 h).1.1) (hSx.2 fun h => hcall (erej.1 h).1)⟩
  | query i sc si =>
    cases o with
    | query o =>
      unfold StepOut.after
      refine Grown.Keeps.bind (G.lit_holds true) fun h1 c hcc => fun X hX => ?_
      dsimp only [Grown.pure]
      intro M s x hR hx hrel
      obtain ⟨caller, payload, rfl, -, -⟩ := decode_query hx
      have htaken : (step v s (.query i caller payload)).outcome.taken = true := by
        obtain ⟨hl, hb, hs⟩ := Step.query_done s i caller payload
        rw [hs]
        obtain ⟨w, rfl, -⟩ | ⟨o, rfl, -⟩ := Step.done_inv hb <;> rfl
      refine ⟨iff_of_true ((hcc X hX M).2 rfl) htaken, fun _ => ?_⟩
      rw [hrel.1]
      exact hR
  | response k j to value =>
    cases o with
    | response o =>
      unfold StepOut.after
      refine Grown.Keeps.bind (B.grown_keeps _ _) fun h1 fk hfk => ?_
      refine Grown.Keeps.bind (G.andT_holds _ _) fun h2 c hcc => fun X hX => ?_
      dsimp only [Grown.pure]
      intro M s x hR hx hrel
      obtain ⟨-, to, value, rfl, -, -⟩ := decode_response hx
      generalize step v s _ = r at hrel ⊢
      simp only [StepOut.Rel, ResponseOut.Rel] at hrel
      have hcM := hcc X hX M
      simp only [TmIn.tm_mk] at hcM
      split at hrel
      · rename_i hr
        have fin := finished_after hrel (now := S.val.now) hR.now ((hfk X (by le_chain)).2 M)
        exact ⟨hcM.trans ⟨fun h => fin.1.1 h.2, fun h => ⟨hr, fin.1.2 h⟩⟩, fun h => fin.2 (hcM.1 h).2⟩
      · rename_i hr
        subst hrel
        exact ⟨iff_of_false (fun h => hr (hcM.1 h).1) (by simp [Outcome.taken]), fun h => absurd (hcM.1 h).1 hr⟩
  | event i sv =>
    cases o with
    | event o =>
      unfold StepOut.after
      refine Grown.Keeps.bind (B.grown_keeps _ _) fun h1 c hcc => fun X hX => ?_
      dsimp only [Grown.pure, TmIn.tm_mk]
      intro M s x hR hx hrel
      obtain ⟨value, rfl, -⟩ := decode_event hx
      exact finished_after hrel.2 hR.now ((hcc X hX).2 M)
  | clock a =>
    cases o with
    | clock o =>
      unfold StepOut.after
      refine Grown.Keeps.bind (B.grown_keeps _ _) fun h1 tk htk => ?_
      refine Grown.Keeps.bind (B.grown_keeps _ _) fun h2 fk hfk => ?_
      refine Grown.Keeps.bind (G.andT_holds _ _) fun h3 c hcc => ?_
      refine Grown.Keeps.bind (G.var_keeps _ a) fun h4 av hav => ?_
      refine Grown.Keeps.bind (G.add_keeps _ _) fun h5 nw hnw => fun X hX => ?_
      dsimp only [Grown.pure, TmIn.lift_tm]
      intro M s x hR hx hrel
      obtain ⟨n, rfl, ha⟩ := decode_clock hx
      generalize step v s _ = r at hrel ⊢
      simp only [StepOut.Rel, ClockOut.Rel] at hrel
      have hcM : X.Holds M c.tm ↔ (X.Holds M o.timely ∧ X.Holds M o.found) ∧ X.Holds M fk.val := by
        rw [hcc X (by le_chain) M, TmIn.tm_mk, TmIn.tm_mk, (htk X (by le_chain)).2 M]
      have hnow : X.den M nw.id = .int (s.now + n) := by
        rw [hnw X hX M, hav X (by le_chain) M, show (⟨S.val.now.id, _⟩ : TmIn _ _).id = S.val.now.id from rfl,
          hR.now, ha]; rfl
      rw [hcM]
      split at hrel
      · rename_i hti
        split at hrel
        · rename_i hfd
          have fin := finished_after hrel (now := nw.tm) hnow ((hfk X (by le_chain)).2 M)
          exact ⟨⟨fun h => fin.1.1 h.2, fun h => ⟨⟨hti, hfd⟩, fin.1.2 h⟩⟩, fun h => fin.2 h.2⟩
        · rename_i hfd
          subst hrel
          exact ⟨iff_of_false (fun h => hfd h.1.2) (by simp [Outcome.taken]), fun h => absurd h.1.2 hfd⟩
      · rename_i hti
        subst hrel
        exact ⟨iff_of_false (fun h => hti h.1.1) (by simp [Outcome.taken]), fun h => absurd h.1.1 hti⟩
  | timer j k =>
    cases o with
    | clock o =>
      unfold StepOut.after
      refine Grown.Keeps.bind (B.grown_keeps _ _) fun h1 tk htk => ?_
      refine Grown.Keeps.bind (B.grown_keeps _ _) fun h2 fk hfk => ?_
      refine Grown.Keeps.bind (G.andT_holds _ _) fun h3 c hcc => fun X hX => ?_
      dsimp only [Grown.pure]
      intro M s x hR hx hrel
      obtain ⟨t, rfl, -⟩ := decode_timer hx
      generalize step v s _ = r at hrel ⊢
      simp only [StepOut.Rel, ClockOut.Rel] at hrel
      have hcM : X.Holds M c.tm ↔ (X.Holds M o.timely ∧ X.Holds M o.found) ∧ X.Holds M fk.val := by
        rw [hcc X hX M, TmIn.tm_mk, TmIn.tm_mk, (htk X (by le_chain)).2 M]
      rw [hcM]
      split at hrel
      · rename_i hti
        split at hrel
        · rename_i hfd
          have fin := finished_after hrel (now := S.val.now) hR.now ((hfk X (by le_chain)).2 M)
          exact ⟨⟨fun h => fin.1.1 h.2, fun h => ⟨⟨hti, hfd⟩, fin.1.2 h⟩⟩, fun h => fin.2 h.2⟩
        · rename_i hfd
          subst hrel
          exact ⟨iff_of_false (fun h => hfd h.1.2) (by simp [Outcome.taken]), fun h => absurd h.1.2 hfd⟩
      · rename_i hti
        subst hrel
        exact ⟨iff_of_false (fun h => hti h.1.1) (by simp [Outcome.taken]), fun h => absurd h.1.1 hti⟩

end

section
variable {lf : LayoutFacts v} {n : Nat}
open TermTable

variable (L) in
/-- The step's out breaks a target of `g`: from `s` with input `x`, where `x`'s command is the step's, the step faults
with a fault `g` covers. -/
def BreaksBy [Runnable v] (X : TermTable) (g : FaultTarget) (inp : SymInput L v lf n) (out : StepOut L v lf inp.stepKind)
    (c : Tm .bool) : Prop :=
  ∀ M s x f, (∀ i c y, x = .command i c y → inp.command? = some (v.commands.get i).name) →
    out.Rel X M L lf s x (step v s x) → (step v s x).outcome = Outcome.halted (.fault f) → g.covers f = true → X.Holds M c

/-- Whether the step breaks a target equal to `g`: any of its targets equal to `g` is broken. -/
def breakT {t : TermTable} (g : FaultTarget) (inp : SymInput L v lf n) (out : StepOutIn L v lf inp.stepKind t) :
    Grown t (TmIn · .bool) :=
  (B.grown _ (Made.mapM (R := fun g X x => x.Valid X ∧ ∀ M, (X.Holds M x ↔ out.val.Breaks X M inp.command? g))
    ((out.val.targets inp.command?).filter (· == g))
    fun g _ _ h' => StepOut.breaks_made inp.command? g (out.valid.le h'))).bind fun {t1} _ cs =>
  G.anyT cs.val ((forall2_all (Q := fun x => x.Valid t1) (Q' := fun _ => True)
    (fun _ _ h => iff_of_true h.1 trivial) (cs.holds t1 (.refl _))).2 fun _ _ => trivial)

theorem breakT_keeps [Runnable v] {t : TermTable} (g : FaultTarget) (inp : SymInput L v lf n)
    (out : StepOutIn L v lf inp.stepKind t) :
    (breakT g inp out).Keeps fun X c => BreaksBy L X g inp out.val c.tm := by
  unfold breakT
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun h1 cs hcs => ?_
  refine (G.anyT_holds _ _).mono fun X hX hc => ?_
  intro M s x f hcmd hrel hf hg
  obtain ⟨g', hg', hm', hb⟩ := rel_faults hcmd hrel hf g (List.contains_iff_mem.1 hg)
  obtain ⟨c', hc', hm⟩ := forall2_mem_left (hcs X ((G.anyT _ _).le.trans hX))
    g' (List.mem_filter.2 ⟨hg', by simp [hm']⟩)
  exact (hc M).2 ⟨c', hc', (hm.2 M).2 hb⟩

variable (L) in
/-- What a step goal claims of the term `c` it builds for a step with terms `o` that does `a`. -/
def StepGoal.Means [Runnable v] : StepGoal → TermTable → (inp : SymInput L v lf n) → StepOut L v lf inp.stepKind →
    Tm .bool × SymState L v → Tm .bool → Prop
  | .taken, _, _, _, a, c => c = a.1
  | .breaks g, X, inp, o, _, c => BreaksBy L X g inp o c

/-- The term the goal asks of a step with terms `o` that does `a`. -/
def StepGoal.build {t : TermTable} : StepGoal → (inp : SymInput L v lf n) → StepOutIn L v lf inp.stepKind t →
    TmIn t .bool × StateIn L v t → Grown t (TmIn · .bool)
  | .taken, _, _, a => .pure a.1
  | .breaks g, inp, o, _ => breakT g inp o

theorem StepGoal.build_keeps [Runnable v] {t : TermTable} (goal : StepGoal) (inp : SymInput L v lf n)
    (o : StepOutIn L v lf inp.stepKind t) (a : TmIn t .bool × StateIn L v t) :
    (goal.build inp o a).Keeps fun X c => goal.Means L X inp o.val (a.1.tm, a.2.val) c.tm := by
  cases goal with
  | taken => exact fun _ _ => rfl
  | breaks g => exact breakT_keeps g inp o

end

section
variable {lf : LayoutFacts v}
open TermTable

/-- The terms a kind's part is read through are in `X`: its step's terms, its pick, its assertion and its after state. -/
def KindPart.Valid {n : Nat} (X : TermTable) (x : KindPart L v lf n) : Prop :=
  x.kind.step.out.Valid X ∧ x.kind.picks.Valid X ∧ x.assert.Valid X ∧ x.after.Valid X

theorem KindPart.Valid.le {n : Nat} {X X' : TermTable} {x : KindPart L v lf n} (h : x.Valid X) (hle : X.Le X') :
    x.Valid X' :=
  ⟨h.1.le hle, h.2.1.le hle, h.2.2.1.le hle, h.2.2.2.le hle⟩

variable (L v lf) in
/-- A kind's part whose terms are in `u`. -/
structure KindPartIn (n : Nat) (u : TermTable) where
  val : KindPart L v lf n
  valid : val.Valid u

variable (L v lf) in
/-- Kinds' parts whose terms are in `u`: plain parts with one proof. -/
structure KindPartsIn (n : Nat) (u : TermTable) where
  val : List (KindPart L v lf n)
  valid : ∀ x ∈ val, x.Valid u

/-- What `unrollKind` claims of the part `x` it builds for the input kind `inp` from `S`, after steps whose out lines
show `shown`, with selector `sel`, whose step goal claims `G`: its pick is exact for the selector and the
case, and its assertion, where the kind is picked, holds exactly where (`sound`, `cover`) the input decodes and
its step from the state is the one its terms describe, its input is shown, and the goal holds. -/
structure KindClaim [Runnable v] (X : TermTable) (hc : v.caller.isStructureFree T = true) (senv : ServiceEnv L P v lf)
    (G : TermTable → (inp : SymInput L v lf senv.nT) → StepOut L v lf inp.stepKind → Tm .bool × SymState L v →
      Tm .bool → Prop)
    (S : SymState L v) (shown : List (Tm .bool × Tm (L.sort .id))) (sel : Tm .int) (inp : SymInput L v lf senv.nT)
    (x : KindPart L v lf senv.nT) : Prop where
  inp : x.kind.inp = inp
  picks : ∀ M, (X.Holds M x.kind.picks ↔ X.den M sel.id = .int x.kind.inp.kind.pick ∧ x.kind.step.out.Hit X M)
  hit : ∀ M, (x.kind.step.out.Hit X M ↔ x.kind.inp.hits senv.toStepEnv M (X.den M S.pending.id) = true)
  sound : ∀ M s seen y, StateRel X M L lf S s → Step.PendingInv P s → IdsExact (T := T) X M L shown seen →
    X.Holds M x.assert → X.Holds M x.kind.picks → x.kind.inp.decode M L hc = some y →
    x.kind.step.out.Rel X M L lf s y (step v s y) ∧ y.Shown seen s ∧
      ∃ a g, AfterMeans X hc S x.kind.inp x.kind.step.out a ∧ a.2 = x.after ∧ G X x.kind.inp x.kind.step.out a g ∧
        X.Holds M g
  cover : ∀ M s seen y, StateRel X M L lf S s → Step.PendingInv P s → IdsExact (T := T) X M L shown seen →
    (X.Holds M x.kind.picks → x.kind.inp.decode M L hc = some y ∧ L.written.input y = true ∧ StepFits L P v s y ∧
      y.Shown seen s ∧ ∀ a g, AfterMeans X hc S x.kind.inp x.kind.step.out a → a.2 = x.after →
        G X x.kind.inp x.kind.step.out a g → x.kind.step.out.Rel X M L lf s y (step v s y) → X.Holds M g) →
    X.Holds M x.assert

variable (L P v) in
/-- What one input kind adds to a step of an unrolled run from `S` with the selector `sel`, after the steps whose out
lines show `shown`: the kind with the condition that it is the one taken, the assertion that where it is taken its step
from `S` holds with a well-formed input within the written bounds of valid names whose made ids are shown, stays within
the bounds and meets `goal`, and the state its step leaves. -/
def unrollKind [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) (goal : StepGoal)
    {t : TermTable} (h0 : senv.tab.Le t) (S : StateIn L v t) (shown : List (Tm .bool × Tm (L.sort .id)))
    (hsh : PairsValid t shown) (sel : TmIn t .int)
    (inp : SymInput L v lf senv.nT) : Grown t (KindPartIn L v lf senv.nT) :=
  have hc := chk.callerStructureFree
  (encodeStep L P v chk senv inp h0 S).bind fun h1 es =>
  have he := es.valid
  (selectsT (sel.lift h1) inp es.out).bind fun {t2} h2 pk =>
  (B.grown (t := t2) _ (SymInput.wfT_made senv.inputs (hc := hc) inp)).bind fun {t3} h3 wf =>
  (B.grown (t := t3) _ (inputT_made (L := L) (hc := hc) inp)).bind fun h4 wr =>
  have l14 := h2.trans (h3.trans h4)
  (StepOut.after ⟨S.val, S.valid.le (h1.trans l14)⟩ inp ⟨es.val.out, he.1.le l14⟩).bind fun h5 af =>
  (goal.build inp ⟨es.val.out, he.1.le (l14.trans h5)⟩ af).bind fun {t6} h6 g =>
  have l16 := h1.trans (l14.trans (h5.trans h6))
  (B.grown (t := t6) _ (SymInput.validT_made senv.inputs (hc := hc) inp (S.valid.2.2.1.le l16))).bind
    fun {t7} h7 va =>
  (B.grown (t := t7) _ (SymInput.knownT_made (hc := hc) inp (hsh.le (l16.trans h7)))).bind
    fun h8 kn =>
  (G.andT ⟨va.val.id, (va.holds _ h8).1⟩ ⟨kn.val.id, (kn.holds _ (.refl _)).1⟩).bind fun h9 a6 =>
  have l69 := h7.trans (h8.trans h9)
  (G.andT (g.lift l69) a6).bind fun h10 a5 =>
  have l1_10 := l14.trans (h5.trans (h6.trans (l69.trans h10)))
  (G.andT ⟨es.val.cond.id, he.2.1.le l1_10⟩ a5).bind fun h11 a4 =>
  (G.andT ⟨es.val.sites.id, he.2.2.2.le (l1_10.trans h11)⟩ a4).bind fun h12 a3 =>
  (G.andT ⟨es.val.codes.id, he.2.2.1.le (l1_10.trans (h11.trans h12))⟩ a3).bind fun h13 a2 =>
  have l4_13 := h5.trans (h6.trans (l69.trans (h10.trans (h11.trans (h12.trans h13)))))
  (G.andT ⟨wr.val.id, (wr.holds _ l4_13).1⟩ a2).bind fun h14 a1 =>
  (G.andT ⟨wf.val.id, (wf.holds _ (h4.trans (l4_13.trans h14))).1⟩ a1).bind fun h15 hd =>
  have l2_15 := h3.trans (h4.trans (l4_13.trans (h14.trans h15)))
  (G.not (pk.lift l2_15)).bind fun h16 np =>
  (G.or np (hd.lift h16)).bind fun h17 asr =>
  have l2_17 := l2_15.trans (h16.trans h17)
  .pure ⟨⟨⟨inp, es.val, pk.tm⟩, asr.tm, af.2.val⟩,
    he.1.le (h2.trans l2_17), (pk.lift l2_17).valid, asr.valid, af.2.valid.le (h6.trans (l69.trans (h10.trans (h11.trans
      (h12.trans (h13.trans (h14.trans (h15.trans (h16.trans h17)))))))))⟩

theorem unrollKind_keeps [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) (goal : StepGoal)
    {t : TermTable} (h0 : senv.tab.Le t) (S : StateIn L v t) (shown : List (Tm .bool × Tm (L.sort .id)))
    (hsh : PairsValid t shown) (sel : TmIn t .int)
    (inp : SymInput L v lf senv.nT) :
    (unrollKind L P v chk senv goal h0 S shown hsh sel inp).Keeps fun X x =>
      KindClaim (P := P) X chk.callerStructureFree senv (goal.Means L) S.val shown sel.tm inp x.val := by
  have hc := chk.callerStructureFree
  unfold unrollKind
  refine Grown.Keeps.bind (encodeStep_keeps _ _ _ _ _) fun h1 es hes => ?_
  refine Grown.Keeps.bind (selectsT_keeps _ _ _) fun h2 pk hpk => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun h3 wf hwf => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun h4 wr hwr => ?_
  refine Grown.Keeps.bind (StepOut.after_keeps hc _ _ _) fun h5 af haf => ?_
  refine Grown.Keeps.bind (StepGoal.build_keeps _ _ _ _) fun h6 g hg => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun h7 va hva => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun h8 kn hkn => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun h9 a6 ha6 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun h10 a5 ha5 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun h11 a4 ha4 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun h12 a3 ha3 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun h13 a2 ha2 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun h14 a1 ha1 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun h15 hd hhd => ?_
  refine Grown.Keeps.bind (G.not_holds _) fun h16 np hnp => ?_
  refine Grown.Keeps.bind (G.or_holds _ _) fun h17 asr hasr => ?_
  intro X hX
  dsimp only [Grown.pure]
  have x16 := h17.trans hX
  have x15 := h16.trans x16
  have x14 := h15.trans x15
  have x13 := h14.trans x14
  have x12 := h13.trans x13
  have x11 := h12.trans x12
  have x10 := h11.trans x11
  have x9 := h10.trans x10
  have x8 := h9.trans x9
  have x7 := h8.trans x8
  have x6 := h7.trans x7
  have x5 := h6.trans x6
  have x4 := h5.trans x5
  have x3 := h4.trans x4
  have x2 := h3.trans x3
  have x1 := h2.trans x2
  have htX := hes X x1
  have hpkX := hpk X x2
  have hafX := haf X x5
  have hgX := hg X x6
  have hasrX : ∀ M, X.Holds M asr.tm ↔ (X.Holds M pk.tm → X.Holds M wf.val ∧ X.Holds M wr.val ∧
      X.Holds M es.val.codes ∧ X.Holds M es.val.sites ∧ X.Holds M es.val.cond ∧ X.Holds M g.tm ∧ X.Holds M va.val ∧
      X.Holds M kn.val) := fun M => by
    simp only [hasr X hX M, hnp X x16 M, TmIn.lift_tm, hhd X x15 M, ha1 X x14 M, ha2 X x13 M, ha3 X x12 M,
      ha4 X x11 M, ha5 X x10 M, ha6 X x9 M, TmIn.tm_mk]
    exact ⟨fun h hp => h.resolve_left (fun hn => hn hp), fun h => (Classical.em _).elim (fun hp => .inr (h hp)) .inl⟩
  have hpicks : ∀ M, (X.Holds M pk.tm ↔ X.den M sel.id = .int inp.kind.pick ∧ es.val.out.Hit X M) :=
    hpkX
  refine ⟨rfl, hpicks, htX.2, ?_, ?_⟩
  · intro M s seen y hR hinv hsn hA hP hy
    obtain ⟨-, -, hcd, hst, hcond, hgM, hvaM, hknM⟩ := (hasrX M).1 hA hP
    have hm := (htX.1 M).2.2 s y hc hR hinv hy hcd hst ((hpicks M).1 hP).2
    refine ⟨hm.2.1 hcond, ⟨((hva X x7).2 M s y hR.fresh hy).1 hvaM,
      ((hkn X x8).2 M seen y hsn hy).1 hknM⟩, (af.1.tm, af.2.val), g.tm, hafX, rfl, hgX, hgM⟩
  · intro M s seen y hR hinv hsn H
    refine (hasrX M).2 fun hP => ?_
    obtain ⟨hy, hwrit, hfit, hshw, hG⟩ := H hP
    have hcd : X.Holds M es.val.codes := ((htX.1 M).1).2 (codesFit_of_decode hy hfit.1)
    have hst : X.Holds M es.val.sites := sites_of_decode htX.1 hy hfit.2.1
    have hm := (htX.1 M).2.2 s y hc hR hinv hy hcd hst ((hpicks M).1 hP).2
    have hcond : X.Holds M es.val.cond := hm.1.2 hfit.2.2.2.2.2
    exact ⟨(hwf X x3).2 M y hy, ((hwr X x4).2 M y hy).2 hwrit, hcd, hst, hcond,
      hG (af.1.tm, af.2.val) g.tm hafX rfl hgX (hm.2.1 hcond), ((hva X x7).2 M s y hR.fresh hy).2 hshw.1,
      ((hkn X x8).2 M seen y hsn hy).2 hshw.2⟩

variable (L P v) in
/-- What `unrollKind` builds of each of `inps`, left to right. -/
def kindParts [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) (goal : StepGoal)
    (shown : List (Tm .bool × Tm (L.sort .id))) :
    List (SymInput L v lf senv.nT) → {t : TermTable} → senv.tab.Le t → StateIn L v t → PairsValid t shown →
      TmIn t .int → Grown t (KindPartsIn L v lf senv.nT)
  | [], _, _, _, _, _ => .pure ⟨[], nofun⟩
  | inp :: inps, _, h0, S, hsh, sel =>
    (unrollKind L P v chk senv goal h0 S shown hsh sel inp).bind fun h1 x =>
    (kindParts chk senv goal shown inps (h0.trans h1) ⟨S.val, S.valid.le h1⟩ (hsh.le h1) (sel.lift h1)).bind
      fun h2 xs =>
    .pure ⟨x.val :: xs.val, fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ x.valid.le h2) (xs.valid y)⟩

theorem kindParts_keeps [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) (goal : StepGoal)
    (shown : List (Tm .bool × Tm (L.sort .id))) :
    (inps : List (SymInput L v lf senv.nT)) → {t : TermTable} → (h0 : senv.tab.Le t) → (S : StateIn L v t) →
    (hsh : PairsValid t shown) → (sel : TmIn t .int) →
    (kindParts L P v chk senv goal shown inps h0 S hsh sel).Keeps fun X xs =>
      Forall2 (fun inp x => KindClaim (P := P) X chk.callerStructureFree senv (goal.Means L) S.val shown sel.tm inp x) inps xs.val
  | [], _, _, _, _, _ => fun _ _ => trivial
  | inp :: inps, _, h0, S, hsh, sel => by
    unfold kindParts
    refine Grown.Keeps.bind (unrollKind_keeps chk senv goal h0 S shown hsh sel inp) fun h1 x hx => ?_
    refine Grown.Keeps.bind (kindParts_keeps chk senv goal shown inps _ _ _ _) fun h2 xs hxs => ?_
    exact fun X hX => ⟨hx X (h2.trans hX), hxs X hX⟩

end

section
variable {lf : LayoutFacts v} {n : Nat} {X : TermTable}
open TermTable

theorem ids_flatten_nil : (yss : List (List (Tm .bool × Tm (L.sort .id)))) →
    (∀ ys ∈ yss, IdsExact (T := T) X M L ys []) → IdsExact (T := T) X M L yss.flatten []
  | [], _ => .nil
  | ys :: yss, h => by
    simpa using (h ys List.mem_cons_self).append (ids_flatten_nil yss fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- The ids of the flattened lists are exactly `l` where the `i`th list's are and every other list's are none. -/
theorem ids_flatten_one {l : List IdV} : (yss : List (List (Tm .bool × Tm (L.sort .id)))) → (i : Nat) →
    (hi : i < yss.length) → IdsExact (T := T) X M L yss[i] l →
    (∀ j (hj : j < yss.length), j ≠ i → IdsExact (T := T) X M L yss[j] []) → IdsExact (T := T) X M L yss.flatten l
  | [], _, hi, _, _ => by simp at hi
  | ys :: yss, 0, _, h, hj => by
    simpa using h.append (ids_flatten_nil yss fun z hz => by
      obtain ⟨j, hjl, rfl⟩ := List.mem_iff_getElem.1 hz
      exact hj (j + 1) (by simpa using hjl) (by omega))
  | ys :: yss, i + 1, hi, h, hj => by
    have h0 : IdsExact (T := T) X M L ys [] := hj 0 (by simp) (by omega)
    simpa using h0.append (ids_flatten_one yss i (by simpa using hi) h
      fun j hjl hne => hj (j + 1) (by simpa using hjl) (by omega))

/-- The state the fold of `SymState.ite` over the parts builds is the first picked part's after state. -/
theorem foldrIte_made : (oks : List (KindPart L v lf n)) → {S : SymState L v} → {st : TermTable} →
    (∀ x ∈ oks, x.kind.picks.Valid st ∧ x.after.Valid st) → S.Valid st →
    Made st (oks.foldrM (fun x r => SymState.ite x.kind.picks x.after r) S st) fun X S' => S'.Valid X ∧
      ∀ M s y, oks.find? (fun x => (X.den M x.kind.picks.id).toBool) = some y → StateRel X M L lf y.after s →
        StateRel X M L lf S' s
  | [], _, _, _, hS => by
    rw [List.foldrM_nil]
    exact Made.pure' fun X hX => ⟨hS.le hX, fun _ _ _ h => by cases h⟩
  | x :: l, S, st, hv, hS => by
    rw [List.foldrM_cons]
    refine Made.bind' (foldrIte_made l (fun y hy => hv y (List.mem_cons_of_mem _ hy)) hS) fun r st1 h1 hr => ?_
    have hx := hv x List.mem_cons_self
    refine (SymState.ite_made (hx.1.le h1) (hx.2.le h1) (hr _ (Le.refl _)).1).mono fun X S' hX hS' =>
      ⟨hS'.1, fun M s y hy hR => ?_⟩
    rw [List.find?_cons] at hy
    split at hy
    · rename_i hp
      cases hy
      exact (hS'.2 lf M s).1 hp hR
    · rename_i hp
      exact (hS'.2 lf M s).2 (by simpa [TermTable.Holds] using hp)
        ((hr X ((SymState.ite_made (hx.1.le h1) (hx.2.le h1) (hr _ (Le.refl _)).1).le.trans hX)).2 M s y hy hR)

/-- The ids the steps' out lines show, each kind's guarded by its condition in `firsts`: where the `i`th condition is
the only one that holds and the `i`th kind's terms are its step's, they are exactly the ids that step shows. -/
theorem showsOf_made [Runnable v] (hc : v.caller.isStructureFree T = true) (oks : List (KindPart L v lf n))
    (firsts : List (Tm .bool)) {st : TermTable} (hv : ∀ x ∈ oks, x.kind.step.out.Valid st)
    (hf : ∀ f ∈ firsts, f.Valid st) :
    Made st ((oks.zip firsts).flatMapM (m := B) (fun (x, g) => do guardIds (pure g) (← x.kind.step.out.shownT L x.kind.inp))
      st) fun X ys => PairsValid X ys ∧ ∀ M i (hi : i < oks.length) (hi' : i < firsts.length),
        X.Holds M firsts[i] → (∀ j (hj : j < firsts.length), j ≠ i → ¬ X.Holds M firsts[j]) →
        ∀ s y, oks[i].kind.inp.decode M L hc = some y → oks[i].kind.step.out.Rel X M L lf s y (step v s y) →
          (∀ f, (step v s y).outcome ≠ .halted (.fault f)) → IdsExact (T := T) X M L ys ((step v s y).shownIds y) := by
  refine (Made.flatMapM (R := fun p X qs => PairsValid X qs ∧ ∀ M, (¬ X.Holds M p.2 → IdsExact (T := T) X M L qs []) ∧
      (X.Holds M p.2 → ∀ s y, p.1.kind.inp.decode M L hc = some y → p.1.kind.step.out.Rel X M L lf s y (step v s y) →
        (∀ f, (step v s y).outcome ≠ .halted (.fault f)) → IdsExact (T := T) X M L qs ((step v s y).shownIds y)))
      _ fun p hp st' h' => ?_).mono fun X ys _ ⟨yss, hyss, he⟩ => ?_
  · obtain ⟨x, g⟩ := p
    have hm := List.of_mem_zip hp
    show Made st' ((do guardIds (pure g) (← x.kind.step.out.shownT L x.kind.inp)) st') _
    refine Made.bind' (shown_exact (hc := hc) ((hv x hm.1).le h')) fun ps st1 h1 hps => ?_
    have hg := (hf g hm.2).le (h'.trans h1)
    have hgm := guardIds_made (T := T) (E := fun _ => True) (G := fun M => st1.Holds M g)
      (fun st2 h2 => Made.pure' fun X hX => ⟨hg.le (h2.trans hX), fun M _ =>
        TermTable.Holds.le (h2.trans hX) hg.1⟩) (hps _ (Le.refl _)).1
    refine hgm.mono fun X qs hX hq => ⟨hq.1, fun M => ⟨fun hn => (hq.2 M trivial).1 fun h => hn ?_,
      fun hh s y hy hrel hnf => (hq.2 M trivial).2 _ ?_ ((hps X (hgm.le.trans hX)).2 M y s hy hrel hnf)⟩⟩
    · exact (TermTable.Holds.le (hgm.le.trans hX) hg.1).2 h
    · exact (TermTable.Holds.le (hgm.le.trans hX) hg.1).1 hh
  · subst he
    have hlen := forall2_length hyss
    simp only [List.length_zip] at hlen
    have hat : ∀ j (hj : j < yss.length), ∃ (h1 : j < oks.length) (h2 : j < firsts.length),
        PairsValid X yss[j] ∧ ∀ M, (¬ X.Holds M firsts[j] → IdsExact (T := T) X M L yss[j] []) ∧
          (X.Holds M firsts[j] → ∀ s y, oks[j].kind.inp.decode M L hc = some y →
            oks[j].kind.step.out.Rel X M L lf s y (step v s y) → (∀ f, (step v s y).outcome ≠ .halted (.fault f)) →
            IdsExact (T := T) X M L yss[j] ((step v s y).shownIds y)) := fun j hj => by
      have h1 : j < oks.length := by omega
      have h2 : j < firsts.length := by omega
      obtain ⟨b, hb, hR⟩ := forall2_getElem? hyss (i := j) (a := (oks[j], firsts[j]))
        (by rw [List.getElem?_eq_getElem (by simp; omega)]; simp)
      rw [List.getElem?_eq_getElem hj] at hb
      cases hb
      exact ⟨h1, h2, hR⟩
    refine ⟨PairsValid.flatten fun ys hys => ?_, fun M i hi hi' hfi hno s y hy hrel hnf => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hys
      exact (hat j hj).2.2.1
    · have hiy : i < yss.length := by omega
      refine ids_flatten_one yss i hiy (((hat i hiy).2.2.2 M).2 hfi s y hy hrel hnf) fun j hj hne => ?_
      obtain ⟨_, h2, _, hjm⟩ := hat j hj
      exact (hjm M).1 (hno j h2 hne)

end

theorem find?_getElem {α : Type} {p : α → Bool} {b : α} : (xs : List α) → xs.find? p = some b →
    ∃ i, ∃ h : i < xs.length, xs[i] = b ∧ ∀ j (hj : j < i), p (xs[j]'(by omega)) = false
  | [], h => by cases h
  | x :: xs, h => by
    rw [List.find?_cons] at h
    split at h
    · cases h
      exact ⟨0, by simp, rfl, fun j hj => by omega⟩
    · rename_i hx
      obtain ⟨i, hi, he, hj⟩ := find?_getElem xs h
      refine ⟨i + 1, by simpa using hi, by simpa using he, fun j hj' => ?_⟩
      cases j with
      | zero => simpa using hx
      | succ j => simpa using hj j (by omega)

section
variable {lf : LayoutFacts v}
open TermTable

/-- What `unrollOne` claims of the step part `o` it builds from `S`, after steps whose out lines show `shown`, with the
selector at the constant `b`, whose step goal claims `G`: its kinds are the placed input kinds of the pick, each picked
exactly where the selector names it and the case holds; where its assertions hold and its step decodes (`sound`), the
picked kind's terms are its step's, the input is shown, the ids shown are the step's, and the goal holds of what the
step does, whose state is the step's after state; where exactly the kinds of an input are picked and the step fits and
meets the goal (`cover`), the assertions hold and the step decodes to the input. -/
structure OneClaim [Runnable v] (X : TermTable) (hc : v.caller.isStructureFree T = true) (senv : ServiceEnv L P v lf)
    (G : TermTable → (inp : SymInput L v lf senv.nT) → StepOut L v lf inp.stepKind → Tm .bool × SymState L v →
      Tm .bool → Prop)
    (S : SymState L v) (shown : List (Tm .bool × Tm (L.sort .id))) (i b : Nat) (p : Option (PickKind v))
    (o : StepPart L v lf senv.nT) : Prop where
  before : o.step.before = S
  tys : o.tys = [.int] ++ (placeKinds (unrollKinds (L := L) v lf senv.nT (i != 0)) (b + 1)).1.flatMap (·.tys)
  sorts : o.sorts = [.int] ++
    (placeKinds (unrollKinds (L := L) v lf senv.nT (i != 0)) (b + 1)).1.flatMap (·.sorts senv.inputs)
  next : o.next = (placeKinds (unrollKinds (L := L) v lf senv.nT (i != 0)) (b + 1)).2
  sel : ∀ M, X.den M o.step.sel.id = M.vars b
  kinds : o.step.kinds.map (·.inp) =
    (placeKinds (unrollKinds (L := L) v lf senv.nT (i != 0)) (b + 1)).1.filter fun inp => p.all (· == inp.kind)
  picks : ∀ k ∈ o.step.kinds, ∀ M, (X.Holds M k.picks ↔ M.vars b = .int k.inp.kind.pick ∧
    k.inp.hits senv.toStepEnv M (X.den M S.pending.id) = true)
  sound : ∀ M s seen y, StateRel X M L lf S s → Step.PendingInv P s → IdsExact (T := T) X M L shown seen →
    (∀ a ∈ o.asserts, X.Holds M a) → o.step.decode X M L hc = some y →
    ∃ k, o.step.taken X M = some k ∧ k.inp.decode M L hc = some y ∧ k.step.out.Rel X M L lf s y (step v s y) ∧
      y.Shown seen s ∧
      ((∀ f, (step v s y).outcome ≠ .halted (.fault f)) →
        IdsExact (T := T) X M L o.step.shows ((step v s y).shownIds y)) ∧
      ∃ a g, AfterMeans X hc S k.inp k.step.out a ∧
        (∀ s', StateRel X M L lf a.2 s' → StateRel X M L lf o.step.after s') ∧ G X k.inp k.step.out a g ∧ X.Holds M g
  cover : ∀ M s seen y, StateRel X M L lf S s → Step.PendingInv P s → IdsExact (T := T) X M L shown seen →
    (∃ k ∈ o.step.kinds, X.Holds M k.picks) → (∀ k ∈ o.step.kinds, X.Holds M k.picks → k.inp.decode M L hc = some y) →
    L.written.input y = true → StepFits L P v s y → y.Shown seen s →
    (∀ k ∈ o.step.kinds, X.Holds M k.picks → k.inp.decode M L hc = some y → ∀ a g, AfterMeans X hc S k.inp k.step.out a →
      G X k.inp k.step.out a g → k.step.out.Rel X M L lf s y (step v s y) → X.Holds M g) →
    (∀ a ∈ o.asserts, X.Holds M a) ∧ o.step.decode X M L hc = some y

/-- The terms a step of an unrolled run is read through are in `X`: the ids it shows and each kind's pick and step
terms. -/
def UnrollStep.Valid {n : Nat} (X : TermTable) (st : UnrollStep L v lf n) : Prop :=
  PairsValid X st.shows ∧ ∀ k ∈ st.kinds, k.picks.Valid X ∧ k.step.out.Valid X

theorem UnrollStep.Valid.le {n : Nat} {X X' : TermTable} {st : UnrollStep L v lf n} (h : st.Valid X) (hle : X.Le X') :
    st.Valid X' :=
  ⟨h.1.le hle, fun k hk => ⟨(h.2 k hk).1.le hle, (h.2 k hk).2.le hle⟩⟩

/-- The terms a step part is read through are in `X`: the state its step leaves, its step's, and its assertions. -/
def StepPart.Valid {n : Nat} (X : TermTable) (o : StepPart L v lf n) : Prop :=
  o.step.after.Valid X ∧ o.step.Valid X ∧ ∀ a ∈ o.asserts, a.Valid X

variable (L v lf) in
/-- A step part whose terms are in `u`. -/
structure StepPartIn (n : Nat) (u : TermTable) where
  val : StepPart L v lf n
  valid : val.Valid u

variable (L P v) in
/-- One step of an unrolled run, step `i` (from 0) from `S` after steps whose out lines show `shown`, with its selector
at the constant `b`, then its kinds' inputs: the types of its constants, its assertions (each kind's, whose step meets
`goal`, then that one kind is taken), the step, and the constant after its last. The state after is the taken kind's
(`S` where none is, which the last assertion rules out), and so are the ids it shows. Responses are no kind of the first
step, since no request waits in the initial state. A step whose pick `p` is fixed encodes only the kinds of that
pick, with every kind's constants still declared, so its constants are the same whatever the pick. -/
def unrollOne [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) (goal : StepGoal)
    {t : TermTable} (h0 : senv.tab.Le t) (S : StateIn L v t) (shown : List (Tm .bool × Tm (L.sort .id))) (hsh : PairsValid t shown) (i b : Nat) (p : Option (PickKind v)) :
    Grown t (StepPartIn L v lf senv.nT) :=
  let pk := placeKinds (unrollKinds (L := L) v lf senv.nT (i != 0)) (b + 1)
  (G.var .int b).bind fun {t1} h1 sel =>
  (kindParts L P v chk senv goal shown (pk.1.filter fun inp => p.all (· == inp.kind)) (h0.trans h1)
    ⟨S.val, S.valid.le h1⟩ (hsh.le h1) sel).bind fun {t2} h2 oks =>
  have hk := oks.valid
  -- The fold of `SymState.ite` is read off its claim; spelled out here it unifies only after unfolding `foldrM`.
  (B.grown (t := t2) _
    (foldrIte_made oks.val (fun x hx => ⟨(hk x hx).2.1, (hk x hx).2.2.2⟩) (S.valid.le (h1.trans h2)))).bind
    fun {t3} h3 S' =>
  (G.lit true).bind fun {t4} h4 tv =>
  (firstPicks (oks.val.map (·.kind.picks)) (fun q hq => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq; exact (hk x hx).2.1.le (h3.trans h4)) tv).bind fun {t5} h5 firsts =>
  (B.grown (t := t5) ((oks.val.zip firsts.ids).flatMapM (m := B) fun (x, g) => do
      guardIds (pure g) (← x.kind.step.out.shownT L x.kind.inp))
    (showsOf_made chk.callerStructureFree oks.val firsts.ids (fun x hx => (hk x hx).1.le (h3.trans (h4.trans h5)))
      firsts.valid)).bind fun h6 shows =>
  have l6 := h3.trans (h4.trans (h5.trans h6))
  (G.anyT (oks.val.map (·.kind.picks)) fun q hq => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq; exact (hk x hx).2.1.le l6).bind fun h7 one =>
  .pure ⟨⟨[.int] ++ pk.1.flatMap (·.tys), [.int] ++ pk.1.flatMap (·.sorts senv.inputs),
      oks.val.map (·.assert) ++ [one.tm], ⟨sel.tm, S.val, S'.val, oks.val.map (·.kind), shows.val⟩, pk.2⟩,
    (S'.holds _ (.refl _)).1.le (h4.trans (h5.trans (h6.trans h7))),
    ⟨(shows.holds _ (.refl _)).1.le h7, fun k hk' => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk'
      exact ⟨(hk x hx).2.1.le (l6.trans h7), (hk x hx).1.le (l6.trans h7)⟩⟩,
    fun a ha => by
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        exact (hk x hx).2.2.1.le (l6.trans h7)
      · rw [List.mem_singleton.1 ha]; exact one.valid⟩

theorem unrollOne_keeps [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) (goal : StepGoal)
    {t : TermTable} (h0 : senv.tab.Le t) (S : StateIn L v t) (shown : List (Tm .bool × Tm (L.sort .id))) (hsh : PairsValid t shown) (i b : Nat) (p : Option (PickKind v)) :
    (unrollOne L P v chk senv goal h0 S shown hsh i b p).Keeps fun X o =>
      OneClaim (P := P) X chk.callerStructureFree senv (goal.Means L) S.val shown i b p o.val := by
  have hc := chk.callerStructureFree
  unfold unrollOne
  refine Grown.Keeps.bind (G.var_keeps _ b) fun h1 sel hsel => ?_
  refine Grown.Keeps.bind (kindParts_keeps chk senv goal shown _ _ _ _ _) fun h2 oks hoks => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun h3 S' hS' => ?_
  refine Grown.Keeps.bind (G.lit_holds true) fun h4 tv htv => ?_
  refine Grown.Keeps.bind (firstPicks_keeps _ _ _) fun h5 firsts hfs => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun h6 shows hsw => ?_
  refine Grown.Keeps.bind (G.anyT_holds _ _) fun h7 one hone => ?_
  intro X hX
  dsimp only [Grown.pure]
  have hkX : ∀ x ∈ oks.val, ∃ inp ∈ (placeKinds (unrollKinds (L := L) v lf senv.nT (i != 0)) (b + 1)).1.filter
      (fun inp => p.all (· == inp.kind)), KindClaim (P := P) X hc senv (goal.Means L) S.val shown sel.tm inp x :=
    fun x hx => forall2_mem_right (hoks X (by le_chain)) x hx
  have hseX := hsel X (by le_chain)
  have hS'X := hS' X (by le_chain)
  have hfsX := hfs X (by le_chain)
  have hswX := hsw X (by le_chain)
  have hpicks : ∀ x ∈ oks.val, ∀ M, (X.Holds M x.kind.picks ↔ M.vars b = .int x.kind.inp.kind.pick ∧
      x.kind.inp.hits senv.toStepEnv M (X.den M S.val.pending.id) = true) := fun x hx M => by
    obtain ⟨_, -, h⟩ := hkX x hx
    rw [h.picks M, h.hit M]
    exact and_congr_left' (by rw [show sel.tm.id = sel.id from rfl, hseX M])
  refine ⟨rfl, rfl, rfl, rfl, hseX, ?_, fun k hk => ?_, ?_, ?_⟩
  · show (oks.val.map (·.kind)).map (·.inp) = _
    rw [List.map_map]
    exact (forall2_map_eq _ id (fun inp x h => h.inp) (forall2_flip (hoks X (by le_chain)))).trans (List.map_id _)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
    exact hpicks x hx
  · intro M s seen y hR hinv hsn hA hy
    simp only [UnrollStep.decode, UnrollStep.taken, TermTable.denOf_eq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hy
    obtain ⟨k, hk, hy⟩ := hy
    rw [List.find?_map] at hk
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hk
    have hxm : x ∈ oks.val := List.mem_of_find?_eq_some hx
    have hxp : X.Holds M x.kind.picks := by simpa [TermTable.Holds] using List.find?_some hx
    obtain ⟨_, -, hK⟩ := hkX x hxm
    obtain ⟨hrel, hshw, a, g, haf, ha2, hG, hg⟩ :=
      hK.sound M s seen y hR hinv hsn (hA _ (List.mem_append_left _ (List.mem_map_of_mem hxm))) hxp hy
    refine ⟨x.kind, by simp only [UnrollStep.taken, TermTable.denOf_eq]; rw [List.find?_map, hx]; rfl, hy, hrel, hshw,
      fun hnf => ?_, a, g, haf, fun s' h => hS'X.2 M s' x hx (ha2 ▸ h), hG, hg⟩
    obtain ⟨i, hi, hxi, hbefore⟩ := find?_getElem oks.val hx
    have hlen : firsts.ids.length = oks.val.length := by rw [hfsX.1, List.length_map]
    have hi' : i < firsts.ids.length := by omega
    have hpk : ∀ j (hj : j < oks.val.length),
        (oks.val.map (·.kind.picks))[j]'(by simpa using hj) = oks.val[j].kind.picks :=
      fun j hj => List.getElem_map ..
    refine hswX.2 M i hi hi' ((hfsX.2 M i hi' (by simpa using hi)).2 ⟨(htv X (by le_chain) M).2 rfl,
      by rw [hpk i hi, hxi]; exact hxp, fun j hj => ?_⟩) (fun j hj hne h => ?_) s y (by rw [hxi]; exact hy)
      (by rw [hxi]; exact hrel) hnf
    · rw [hpk j (by omega)]
      have := hbefore j hj
      simpa [TermTable.Holds] using this
    · have hj' : j < oks.val.length := by omega
      have hh := (hfsX.2 M j hj (by simpa using hj')).1 h
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have := hbefore j hlt
        rw [hpk j hj'] at hh
        exact absurd hh.2.1 (by simpa [TermTable.Holds] using this)
      · exact hh.2.2 i hgt (by rw [hpk i hi, hxi]; exact hxp)
  · intro M s seen y hR hinv hsn ⟨k, hk, hkp⟩ hof hwr hfit hshw hG
    refine ⟨fun a ha => ?_, ?_⟩
    · rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        obtain ⟨_, -, hK⟩ := hkX x hx
        exact hK.cover M s seen y hR hinv hsn fun hp => ⟨hof x.kind (List.mem_map_of_mem hx) hp, hwr, hfit, hshw,
          fun a g haf _ hg hrel => hG x.kind (List.mem_map_of_mem hx) hp (hof x.kind (List.mem_map_of_mem hx) hp)
            a g haf hg hrel⟩
      · rw [List.mem_singleton.1 ha]
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
        exact (hone X hX M).2 ⟨_, List.mem_map_of_mem hx, hkp⟩
    · simp only [UnrollStep.decode, UnrollStep.taken, TermTable.denOf_eq, Option.bind_eq_bind]
      obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1
        ((List.find?_isSome (p := fun k => (X.den M k.picks.id).toBool)).2 ⟨k, hk, by exact hkp⟩)
      rw [hk']
      exact hof k' (List.mem_of_find?_eq_some hk') (by simpa [TermTable.Holds] using List.find?_some hk')

end

section
variable {lf : LayoutFacts v}
open TermTable

/-- The steps `unrollSteps` builds from `S`, after steps whose out lines show `shown`, from step `i` with the first
selector at the constant `b`, one per pick of `fs`: each step's part as `unrollOne` claims it (`OneClaim`, every step
taken), each from the state the one before leaves, and the result made of them. -/
inductive OneChain [Runnable v] (X : TermTable) (hc : v.caller.isStructureFree T = true) (senv : ServiceEnv L P v lf) :
    SymState L v → List (Tm .bool × Tm (L.sort .id)) → Nat → Nat → List (Option (PickKind v)) →
      UnrollPart L v lf senv.nT → Prop
  | nil {S shown i b} : OneChain X hc senv S shown i b [] ⟨[], [], [], [], S⟩
  | cons {S shown i b p fs} {o : StepPart L v lf senv.nT} {r : UnrollPart L v lf senv.nT} :
    OneClaim (P := P) X hc senv (fun _ _ _ a g => g = a.1) S shown i b p o →
    OneChain X hc senv o.step.after (shown ++ o.step.shows) (i + 1) o.next fs r →
    OneChain X hc senv S shown i b (p :: fs)
      ⟨o.tys ++ r.tys, o.sorts ++ r.sorts, o.asserts ++ r.asserts, o.step :: r.steps, r.last⟩

/-- The terms some unrolled steps are read through are in `X`: their assertions, the state they leave and their
steps'. -/
def UnrollPart.Valid {n : Nat} (X : TermTable) (r : UnrollPart L v lf n) : Prop :=
  (∀ a ∈ r.asserts, a.Valid X) ∧ r.last.Valid X ∧ ∀ st ∈ r.steps, st.Valid X

variable (L v lf) in
/-- Unrolled steps whose terms are in `u`. -/
structure UnrollPartIn (n : Nat) (u : TermTable) where
  val : UnrollPart L v lf n
  valid : val.Valid u

variable (L P v) in
/-- The steps of an unrolled run from step `i`, one per pick of `fs` (none: every kind), from `S` after steps whose out
lines show `shown`, with the first selector at the constant `b`. -/
def unrollSteps [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) :
    List (Option (PickKind v)) → {t : TermTable} → senv.tab.Le t → StateIn L v t →
      (shown : List (Tm .bool × Tm (L.sort .id))) → PairsValid t shown → Nat → Nat →
        Grown t (UnrollPartIn L v lf senv.nT)
  | [], _, _, S, _, _, _, _ => .pure ⟨⟨[], [], [], [], S.val⟩, nofun, S.valid, nofun⟩
  | p :: fs, _, h0, S, shown, hsh, i, b =>
    (unrollOne L P v chk senv .taken h0 S shown hsh i b p).bind fun h1 o =>
    let after := o.val.step.after
    let shows := o.val.step.shows
    (unrollSteps chk senv fs (h0.trans h1) ⟨after, o.valid.1⟩ (shown ++ shows) ((hsh.le h1).append o.valid.2.1.1)
      (i + 1) o.val.next).bind fun h2 r =>
    .pure ⟨⟨o.val.tys ++ r.val.tys, o.val.sorts ++ r.val.sorts, o.val.asserts ++ r.val.asserts,
        o.val.step :: r.val.steps, r.val.last⟩,
      fun a ha => (List.mem_append.1 ha).elim (fun ha => (o.valid.2.2 a ha).le h2) (r.valid.1 a), r.valid.2.1,
      fun st hst => (List.mem_cons.1 hst).elim (fun e => e ▸ o.valid.2.1.le h2) (r.valid.2.2 st)⟩

theorem unrollSteps_keeps [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) :
    (fs : List (Option (PickKind v))) → {t : TermTable} → (h0 : senv.tab.Le t) → (S : StateIn L v t) →
    (shown : List (Tm .bool × Tm (L.sort .id))) → (hsh : PairsValid t shown) → (i b : Nat) →
    (unrollSteps L P v chk senv fs h0 S shown hsh i b).Keeps fun X r =>
      OneChain (P := P) X chk.callerStructureFree senv S.val shown i b fs r.val
  | [], _, _, _, _, _, _, _ => fun _ _ => .nil
  | p :: fs, _, h0, S, shown, hsh, i, b => by
    unfold unrollSteps
    refine Grown.Keeps.bind (unrollOne_keeps chk senv _ h0 S shown hsh i b p) fun h1 o ho => ?_
    refine Grown.Keeps.bind (unrollSteps_keeps chk senv fs _ _ _ _ _ _) fun h2 r hr => ?_
    intro X hX
    exact .cons (ho X (h2.trans hX)) (hr X hX)

/-- The terms an unrolled base builds on are in `X`: its assertions, its last state and its steps'. -/
def UnrollBase.Valid {n : Nat} (X : TermTable) (U : UnrollBase L v lf n) : Prop :=
  (∀ a ∈ U.asserts, a.Valid X) ∧ U.last.Valid X ∧ ∀ st ∈ U.steps, st.Valid X

theorem UnrollBase.Valid.le {n : Nat} {X X' : TermTable} {U : UnrollBase L v lf n} (h : U.Valid X) (hle : X.Le X') :
    U.Valid X' :=
  ⟨fun a ha => (h.1 a ha).le hle, h.2.1.le hle, fun st hst => (h.2.2 st hst).le hle⟩

variable (L v lf) in
/-- An unrolled base whose terms are in the table `u`. -/
structure BaseRoots (n : Nat) (u : TermTable) where
  base : UnrollBase L v lf n
  valid : base.Valid u

/-- The base in a table that keeps its own. -/
@[inline] def BaseRoots.lift {n : Nat} {u u' : TermTable} (U : BaseRoots L v lf n u) (h : u.Le u') :
    BaseRoots L v lf n u' :=
  ⟨U.base, U.valid.le h⟩

variable (L P v) in
/-- `U` with the steps `unrollSteps` builds from its last state, one per pick of `fs`. -/
-- Irreducible so that unifying the runs built on it does not evaluate it.
@[irreducible] def extendBase [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) {t : TermTable}
    (h0 : senv.tab.Le t) (U : BaseRoots L v lf senv.nT t) (fs : List (Option (PickKind v))) :
    Grown t (BaseRoots L v lf senv.nT) :=
  (unrollSteps L P v chk senv fs h0 ⟨U.base.last, U.valid.2.1⟩ (U.base.steps.flatMap (·.shows))
    (PairsValid.flatten fun ys hys => by
      obtain ⟨st', hst, rfl⟩ := List.mem_map.1 hys; exact (U.valid.2.2 st' hst).1)
    U.base.steps.length U.base.tys.length).bind fun h r =>
  .pure ⟨⟨U.base.datatypes, U.base.tys ++ r.val.tys, U.base.vars ++ r.val.sorts, U.base.asserts ++ r.val.asserts,
      U.base.steps ++ r.val.steps, r.val.last⟩,
    fun a ha => (List.mem_append.1 ha).elim (fun ha => (U.valid.1 a ha).le h) (r.valid.1 a), r.valid.2.1,
    fun st hst => (List.mem_append.1 hst).elim (fun hst => (U.valid.2.2 st hst).le h) (r.valid.2.2 st)⟩

/-- `extendBase` adds to `U` the steps `unrollSteps` builds from its last state. -/
theorem extendBase_keeps [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) {t : TermTable}
    (h0 : senv.tab.Le t) (U : BaseRoots L v lf senv.nT t) (fs : List (Option (PickKind v))) :
    (extendBase L P v chk senv h0 U fs).Keeps fun X U' => ∃ r,
      OneChain (P := P) X chk.callerStructureFree senv U.base.last (U.base.steps.flatMap (·.shows))
        U.base.steps.length U.base.tys.length fs r ∧
      U'.base = ⟨U.base.datatypes, U.base.tys ++ r.tys, U.base.vars ++ r.sorts, U.base.asserts ++ r.asserts,
        U.base.steps ++ r.steps, r.last⟩ := by
  unfold extendBase
  refine Grown.Keeps.bind (unrollSteps_keeps chk senv fs _ _ _ _ _ _) fun _ r hr => ?_
  intro X hX
  exact ⟨r.val, hr X hX, rfl⟩

end

section
variable {lf : LayoutFacts v}
open TermTable

variable (L) in
/-- The step `st` of an unrolled run, in the model `M` of `X`, is the step with input `x` from `s`: the kind it takes
decodes to `x` with terms that are the step's, the step is taken, and its states before and after are the step's. -/
def StepAt [Runnable v] (X : TermTable) (M : SolverModel) (hc : v.caller.isStructureFree T = true) {n : Nat}
    (st : UnrollStep L v lf n) (s : State v) (x : Input v) : Prop :=
  (∃ k, st.taken X M = some k ∧ k.inp.decode M L hc = some x ∧ k.step.out.Rel X M L lf s x (step v s x)) ∧
    (step v s x).outcome.taken = true ∧ StateRel X M L lf st.after (step v s x).state ∧ StateRel X M L lf st.before s

variable (L) in
/-- The steps of an unrolled run, in the model `M` of `X`, are the run with inputs `xs` from `s`. -/
def UnrollRun [Runnable v] (X : TermTable) (M : SolverModel) (hc : v.caller.isStructureFree T = true) {n : Nat} :
    State v → List (UnrollStep L v lf n) → List (Input v) → Prop
  | _, [], [] => True
  | s, st :: sts, x :: xs => st.decode X M L hc = some x ∧ StepAt L X M hc st s x ∧
    UnrollRun X M hc (step v s x).state sts xs
  | _, _, _ => False

/-- A run's step part, where its assertions hold and it decodes, is the step with the decoded input, which is shown,
and the ids its out lines show are the step's. -/
theorem OneClaim.at_ [Runnable v] {X : TermTable} {hc : v.caller.isStructureFree T = true} {senv : ServiceEnv L P v lf}
    {S : SymState L v} {shown : List (Tm .bool × Tm (L.sort .id))} {i b : Nat} {p : Option (PickKind v)}
    {o : StepPart L v lf senv.nT} (h : OneClaim (P := P) X hc senv (fun _ _ _ a g => g = a.1) S shown i b p o)
    {M : SolverModel} {s : State v} {seen : List IdV} (hR : StateRel X M L lf S s) (hinv : Step.PendingInv P s)
    (hs : IdsExact (T := T) X M L shown seen) (hA : ∀ a ∈ o.asserts, X.Holds M a) {x : Input v}
    (hx : o.step.decode X M L hc = some x) :
    StepAt L X M hc o.step s x ∧ x.Shown seen s ∧ IdsExact (T := T) X M L o.step.shows ((step v s x).shownIds x) := by
  obtain ⟨k, hk, hdec, hrel, hshw, hids, a, g, haf, hafter, rfl, hg⟩ := h.sound M s seen x hR hinv hs hA hx
  have hm := haf M s x hR hdec hrel
  have htk := hm.1.1 hg
  exact ⟨⟨⟨k, hk, hdec, hrel⟩, htk, hafter _ (hm.2 hg), h.before ▸ hR⟩, hshw,
    hids fun f => Outcome.taken_fault htk f⟩

/-- What some unrolled steps add, then what more steps add. -/
def _root_.Tazuna.Smt.UnrollPart.append {n : Nat} (r r' : UnrollPart L v lf n) : UnrollPart L v lf n :=
  ⟨r.tys ++ r'.tys, r.sorts ++ r'.sorts, r.asserts ++ r'.asserts, r.steps ++ r'.steps, r'.last⟩

theorem OneClaim.next_eq [Runnable v] {X : TermTable} {hc : v.caller.isStructureFree T = true}
    {senv : ServiceEnv L P v lf} {G : TermTable → (inp : SymInput L v lf senv.nT) → StepOut L v lf inp.stepKind →
      Tm .bool × SymState L v → Tm .bool → Prop} {S : SymState L v} {shown : List (Tm .bool × Tm (L.sort .id))}
    {i b : Nat} {p : Option (PickKind v)} {o : StepPart L v lf senv.nT}
    (h : OneClaim (P := P) X hc senv G S shown i b p o) : o.next = b + o.tys.length := by
  have hk := placeKinds_at (unrollKinds v lf senv.nT (i != 0)) (b + 1) (unrollKinds_terms (L := L))
  have e1 : ((placeKinds (unrollKinds (L := L) v lf senv.nT (i != 0)) (b + 1)).1.flatMap fun x => x.tys).length =
      ((placeKinds (unrollKinds (L := L) v lf senv.nT (i != 0)) (b + 1)).1.flatMap SymInput.tys).length := rfl
  have e2 := congrArg List.length h.tys
  simp only [List.length_append, List.length_singleton] at e2
  rw [h.next]
  omega

theorem OneChain.length [Runnable v] {X : TermTable} {hc : v.caller.isStructureFree T = true}
    {senv : ServiceEnv L P v lf} {S : SymState L v} {shown : List (Tm .bool × Tm (L.sort .id))} {i b : Nat}
    {fs : List (Option (PickKind v))} {r : UnrollPart L v lf senv.nT} (h : OneChain (P := P) X hc senv S shown i b fs r) :
    r.steps.length = fs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- A chain of steps, then a chain from where it ends, is a chain of both. -/
theorem OneChain.append [Runnable v] {X : TermTable} {hc : v.caller.isStructureFree T = true}
    {senv : ServiceEnv L P v lf} {S : SymState L v} {shown : List (Tm .bool × Tm (L.sort .id))} {i b : Nat}
    {fs : List (Option (PickKind v))} {r : UnrollPart L v lf senv.nT} (h : OneChain (P := P) X hc senv S shown i b fs r) :
    {gs : List (Option (PickKind v))} → {r' : UnrollPart L v lf senv.nT} →
    OneChain (P := P) X hc senv r.last (shown ++ r.steps.flatMap (·.shows)) (i + fs.length) (b + r.tys.length) gs r' →
    OneChain (P := P) X hc senv S shown i b (fs ++ gs) (r.append r') := by
  induction h with
  | nil =>
    intro gs r' h'
    simpa [UnrollPart.append] using h'
  | @cons S shown i b p fs o r1 ho _ ih =>
    intro gs r' h'
    have e := ho.next_eq
    have h'' : OneChain (P := P) X hc senv r1.last ((shown ++ o.step.shows) ++ r1.steps.flatMap (·.shows))
        (i + 1 + fs.length) (o.next + r1.tys.length) gs r' := by
      rw [e, List.append_assoc]
      simpa [Nat.add_assoc, Nat.add_comm 1] using h'
    simpa [UnrollPart.append, List.append_assoc] using OneChain.cons ho (ih h'')

/-- The constants a chain of steps declares are fixed by where it starts and how many steps it has. -/
theorem OneChain.tys_eq [Runnable v] {X X' : TermTable} {hc : v.caller.isStructureFree T = true}
    {senv : ServiceEnv L P v lf} {S S' : SymState L v} {shown shown' : List (Tm .bool × Tm (L.sort .id))} {i b : Nat}
    {fs fs' : List (Option (PickKind v))} {r r' : UnrollPart L v lf senv.nT}
    (h : OneChain (P := P) X hc senv S shown i b fs r) (h' : OneChain (P := P) X' hc senv S' shown' i b fs' r')
    (hl : fs.length = fs'.length) : r.tys = r'.tys := by
  induction h generalizing S' shown' fs' r' with
  | nil =>
    cases h' with
    | nil => rfl
    | cons => simp at hl
  | cons ho _ ih =>
    cases h' with
    | nil => simp at hl
    | cons ho' h2 =>
      rw [ho'.next, ← ho.next] at h2
      show _ ++ _ = _ ++ _
      rw [ho.tys, ho'.tys, ih h2 (by simpa using hl)]

/-- The constants a chain of steps declares are those of a chain one step shorter from the same start, then those of
any step part after it. -/
theorem OneChain.tys_snoc [Runnable v] {X X' X'' : TermTable} {hc : v.caller.isStructureFree T = true}
    {senv : ServiceEnv L P v lf}
    {G : TermTable → (inp : SymInput L v lf senv.nT) → StepOut L v lf inp.stepKind → Tm .bool × SymState L v →
      Tm .bool → Prop} {S S' S'' : SymState L v} {shown shown' shown'' : List (Tm .bool × Tm (L.sort .id))} {i b : Nat}
    {p p' : Option (PickKind v)} {o : StepPart L v lf senv.nT} :
    {fs fs' : List (Option (PickKind v))} → {r r1 : UnrollPart L v lf senv.nT} →
    OneChain (P := P) X hc senv S shown i b (fs ++ [p]) r → OneChain (P := P) X' hc senv S' shown' i b fs' r1 →
    fs.length = fs'.length →
    OneClaim (P := P) X'' hc senv G S'' shown'' (i + fs'.length) (b + r1.tys.length) p' o → r.tys = r1.tys ++ o.tys := by
  intro fs fs' r r1 h h1 hl ho
  induction h1 generalizing fs r S shown with
  | nil =>
    cases fs with
    | cons => simp at hl
    | nil =>
      cases h with
      | cons ho0 hn =>
        cases hn with
        | nil =>
          show _ ++ [] = [] ++ _
          rw [List.append_nil, List.nil_append, ho0.tys, ho.tys]
          simp
  | @cons S1 sh1 i1 b1 p1 fs1 o1 r1' ho1 h1' ih =>
    cases fs with
    | nil => simp at hl
    | cons q fsr =>
      cases h with
      | cons ho2 h2 =>
        rw [ho2.next, ← ho1.next] at h2
        have e := ho1.next_eq
        have ho' : OneClaim (P := P) X'' hc senv G S'' shown'' (i1 + 1 + fs1.length) (o1.next + r1'.tys.length) p' o := by
          rw [e]
          simpa [Nat.add_assoc, Nat.add_comm 1] using ho
        have := ih h2 (by simpa using hl) ho'
        show _ ++ _ = (_ ++ _) ++ _
        rw [ho2.tys, ho1.tys, this]
        simp only [List.append_assoc]

/-- What holds of every input kind's types holds of every constant's type a step part declares. -/
theorem OneClaim.tys_all [Runnable v] {X : TermTable} {hc : v.caller.isStructureFree T = true}
    {senv : ServiceEnv L P v lf}
    {G : TermTable → (inp : SymInput L v lf senv.nT) → StepOut L v lf inp.stepKind → Tm .bool × SymState L v →
      Tm .bool → Prop} {S : SymState L v} {shown : List (Tm .bool × Tm (L.sort .id))} {i b : Nat}
    {f : Option (PickKind v)} {o : StepPart L v lf senv.nT} (h : OneClaim (P := P) X hc senv G S shown i b f o)
    {Q : Ty → Prop} (h0 : Q .int)
    (hq : ∀ ans, ∀ p ∈ unrollKinds (L := L) v lf senv.nT ans, ∀ c, ∀ t ∈ (p.2 c).tys, Q t) :
    ∀ t ∈ o.tys, Q t := by
  have hat := placeKinds_at _ (b + 1) (unrollKinds_terms (L := L) (v := v) (lf := lf) (n := senv.nT) (ans := i != 0))
  intro t ht
  rw [h.tys] at ht
  simp only [List.singleton_append, List.mem_cons, List.mem_flatMap] at ht
  rcases ht with rfl | ⟨y, hy, ht⟩
  · exact h0
  · obtain ⟨⟨p, hpk, c, rfl⟩, -⟩ := hat.2 y hy
    exact hq _ p hpk c t ht

/-- What holds of every input kind's types holds of every constant's type some unrolled steps declare. -/
theorem OneChain.tys_all [Runnable v] {X : TermTable} {hc : v.caller.isStructureFree T = true}
    {senv : ServiceEnv L P v lf} {S : SymState L v} {shown : List (Tm .bool × Tm (L.sort .id))} {i b : Nat}
    {fs : List (Option (PickKind v))} {r : UnrollPart L v lf senv.nT} (h : OneChain (P := P) X hc senv S shown i b fs r)
    {Q : Ty → Prop} (h0 : Q .int)
    (hq : ∀ ans, ∀ p ∈ unrollKinds (L := L) v lf senv.nT ans, ∀ c, ∀ t ∈ (p.2 c).tys, Q t) :
    ∀ t ∈ r.tys, Q t := by
  induction h with
  | nil => exact fun _ h => nomatch h
  | cons ho _ ih => exact fun t ht => (List.mem_append.1 ht).elim (ho.tys_all h0 hq t) (ih t)

theorem OneChain.sorts [Runnable v] {X : TermTable} {hc : v.caller.isStructureFree T = true}
    {senv : ServiceEnv L P v lf} {S : SymState L v} {shown : List (Tm .bool × Tm (L.sort .id))} {i b : Nat}
    {fs : List (Option (PickKind v))} {r : UnrollPart L v lf senv.nT} (h : OneChain (P := P) X hc senv S shown i b fs r) :
    r.tys.mapM L.sort? = some r.sorts := by
  induction h with
  | nil => rfl
  | cons ho _ ih =>
    rw [List.mapM_append, ih, ho.tys, ho.sorts, List.mapM_append, mapM_flatMap_some (SymInput.sorts_eq senv.inputs)]
    rfl

end

/-- An unrolled base in a table that keeps the service's. -/
abbrev BaseIn (L : Layout) (P : List (AnySite T)) (v : ServiceV T) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf) :=
  Grown senv.tab (BaseRoots L v lf senv.nT)

/-- The base `p` with a step added, built in a fork of its table. -/
def BaseIn.extend (L : Layout) (P : List (AnySite T)) (v : ServiceV T) [Runnable v] (chk : Checked P v)
    {lf : LayoutFacts v} (senv : ServiceEnv L P v lf) (p : BaseIn L P v senv) : BaseIn L P v senv :=
  have hf := TermTable.le_fork p.tab
  .weaken (p.le.trans hf) (extendBase L P v chk senv (p.le.trans hf) (p.val.lift hf) [none])

/-- Search's base of `d` steps and its table: the base of one step fewer with a step added (`BaseIn.extend`); no steps
in the service's table. -/
def depthChain (L : Layout) (P : List (AnySite T)) (v : ServiceV T) [Runnable v] (chk : Checked P v)
    {lf : LayoutFacts v} (senv : ServiceEnv L P v lf) : Nat → BaseIn L P v senv
  | 0 => .pure ⟨initBase L P v senv, fun _ h => (nomatch h), senv.ok.init.1, fun _ h => (nomatch h)⟩
  | d + 1 => (depthChain L P v chk senv d).extend L P v chk senv

section
variable {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf)

/-- Search's base of `d` steps is a chain of `d` steps from the initial state, in every table that keeps its own. -/
theorem depthChain_chain : (d : Nat) → ∀ X, (depthChain L P v chk senv d).tab.Le X → ∃ r,
    OneChain (P := P) X chk.callerStructureFree senv senv.init [] 0 0 (List.replicate d none) r ∧
      (depthChain L P v chk senv d).val.base = ⟨senv.datatypes, r.tys, r.sorts, r.asserts, r.steps, r.last⟩
  | 0, X, hX => ⟨⟨[], [], [], [], senv.init⟩, .nil, rfl⟩
  | d + 1, X, hX => by
    have hf := TermTable.le_fork (depthChain L P v chk senv d).tab
    have hX' : (extendBase L P v chk senv ((depthChain L P v chk senv d).le.trans hf)
        ((depthChain L P v chk senv d).val.lift hf) [none]).tab.Le X := hX
    obtain ⟨r', hr', hU⟩ := extendBase_keeps chk senv _ _ [none] X hX'
    obtain ⟨r, hr, hb⟩ := depthChain_chain d X (hf.trans ((extendBase L P v chk senv _ _ [none]).le.trans hX'))
    show ∃ r, _ ∧ (extendBase L P v chk senv ((depthChain L P v chk senv d).le.trans hf)
      ((depthChain L P v chk senv d).val.lift hf) [none]).val.base = _
    rw [hU]
    simp only [BaseRoots.lift] at hr' ⊢
    rw [hb] at hr' ⊢
    have hlen := hr.length
    simp only [List.length_replicate] at hlen
    rw [hlen] at hr'
    exact ⟨r.append r', by rw [List.replicate_succ']; exact hr.append (by simpa using hr'), rfl⟩

theorem depthChain_dts (d : Nat) : L.datatypes? lf.table = some (depthChain L P v chk senv d).val.base.datatypes := by
  obtain ⟨r, -, hb⟩ := depthChain_chain chk senv d _ (.refl _)
  rw [hb]
  exact senv.hdatatypes

theorem depthChain_vars (d : Nat) :
    (depthChain L P v chk senv d).val.base.tys.mapM L.sort? = some (depthChain L P v chk senv d).val.base.vars := by
  obtain ⟨r, hr, hb⟩ := depthChain_chain chk senv d _ (.refl _)
  rw [hb]
  exact hr.sorts

/-- What holds of every input kind's types holds of every constant's type search's base of `d` steps declares. -/
theorem depthChain_tys_all {Q : Ty → Prop} (h0 : Q .int)
    (hq : ∀ ans, ∀ p ∈ unrollKinds (L := L) v lf senv.nT ans, ∀ c, ∀ t ∈ (p.2 c).tys, Q t) (d : Nat) :
    ∀ t ∈ (depthChain L P v chk senv d).val.base.tys, Q t := by
  obtain ⟨r, hr, hb⟩ := depthChain_chain chk senv d _ (.refl _)
  rw [hb]
  exact hr.tys_all h0 hq

theorem depthChain_within (d : Nat) : ∀ t ∈ (depthChain L P v chk senv d).val.base.tys, t.within T.size = true :=
  depthChain_tys_all chk senv (Q := fun t => t.within T.size = true) rfl (fun _ _ hp c => unrollKinds_within hp c) d

theorem cube_sorts (hL : SortedLayout L lf.table) (d : Nat) :
    SortsInhabited L lf.table (depthChain L P v chk senv d).val.base.tys :=
  sorts_inhabited hL (depthChain_dts chk senv d) (depthChain_vars chk senv d) fun t ht => .inl
    (lf.isStructureFree_push (depthChain_within chk senv d t ht)
      (depthChain_tys_all chk senv (Q := fun t => t.isStructureFree T = true) rfl
        (fun _ _ hp c => unrollKinds_isStructureFree chk.callerStructureFree hp c) d t ht))

end

end

end Tazuna.Smt
