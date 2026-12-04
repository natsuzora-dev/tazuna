import Tazuna.Smt.CommuteLine

/-! Every own effect waiting in a cascade is coded by a value of the effect datatype (`QueueCoded`), wherever the
cascade starts with such effects and every step it takes fits the slots: an own step's encoding relates each own
effect it queues to a value of the effect datatype (`AccRel`'s own slots). Where the commute lines read `Prove.proved`, every step from a state that fits the
slots fits too (the bound question of the effect's kind with itself is unsat), so the lines need no more than the
states to fit; where they read `Prove.withinBounds`, the steps' fit is the scope they state. -/

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {L : Layout} {M : Model} {T : List TypeDecl} {v : ServiceV}

/-- A commute question's encoding of its first step: where the codes hold and the effect's own step fits the slots, each
own effect the step queues is coded. -/
theorem commute_queued {P : List AnySite} (chk : Checked P T v)
    (senv : ServiceEnv L v (shapes v)) {S : SymState L v (shapes v)} {a0 : Step.Acc v} (hR : StateRel M L T (shapes v) S a0.state)
    {t1 t2 : TTerm (.dt senv.dE)} {x1 : OwnEffectV v.event}
    (hx1 : RelV L (.dsl .effect [v.event]) (EffectV.own x1) (t1.denote M))
    (hreach1 : x1.Reach P)
    {k1 k2 : OwnPlace L v.event} (ht1 : Holds M (.is senv.dE (L.ownCtor v.event k1) t1))
    {o : CommuteOut} {w : Nat} (henc : encodeCommute L T P v senv S t1 t2 k1 k2 w = .ok o) (hcodes : Holds M o.codes)
    (hfit : ownFits L.count T a0.state x1) :
    ∀ b, Step.runOwn T a0 x1 = .ok b → ∃ os, b.own = a0.own ++ os ∧ ∀ y ∈ os, ∃ z, RelV L (.dsl .effect [v.event]) (EffectV.own y) z := by
  obtain ⟨r, hr, henc⟩ := bind_ok.1 henc
  obtain ⟨apply, ca, y1, y2, happ, h1, -, -, -, -, -, hq1, -, hrc⟩ := commuteSteps_ok hr
  obtain ⟨⟨⟨ko1, a1⟩, c1⟩, _, _, _, _, _, codes⟩ := r
  dsimp only at h1 hrc
  subst hrc
  iterate 5 obtain ⟨_, -, henc⟩ := bind_ok.1 henc
  obtain rfl := pure_ok.1 henc
  simp only [holds_allT, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hcodes
  obtain ⟨hca, hy1, -⟩ := hcodes
  replace hy1 := (ownCodesT_exact hq1).1 hy1
  have hshs : ∀ sh ∈ shapes v, sh.InSites P := fun _ => shapes_inSites chk.reach
  obtain ⟨vals1, he1, hk1⟩ := own_key hx1 ht1 rfl
  have hq0 : (TTerm.int 0).denote M = .int ((0 : Nat) : Int) := rfl
  have eA1 := ownKind_encode chk hshs (shapesHold_shapes chk.sites chk.reach) a0 happ hca senv hR.records hR.now hR.fresh hR.nextId hq0
    hR.machines x1 hreach1 he1 hk1 h1 hy1
  obtain ⟨-, hA1⟩ := eA1.2 (eA1.1.2 hfit)
  intro b hb
  revert hA1
  cases ko1.fault? M with
  | some g => intro hA1; rw [hA1] at hb; cases hb
  | none =>
    intro hA1
    rw [hb] at hA1
    obtain ⟨-, -, -, -, -, os, hos, -, hrel⟩ := hA1.ends
    exact ⟨os, hos, ownRel_coded hrel⟩

end

section
variable {L : Layout} {T : List TypeDecl} {v : ServiceV}

/-- What the commute lines say of a waiting own effect's step from a state that fits the slots: where each line reads
proved, or within the bounds and the step fits, each own effect the step queues is coded. -/
theorem queued_at {P : List AnySite} (chk : Checked P T v) (hL : SortedLayout L)
    (senv : ServiceEnv L v (shapes v)) {coded : StateCoded L v}
    {a0 : Step.Acc v} (hkeys : Step.KeysOk T a0.state) (hW : Within L (shapes v) a0.state)
    (hinv : Step.PendingInv P a0.state) (hsupp : Step.StateSupp a0.state) (hqk : Step.QueueOk P a0)
    {x : OwnEffectV v.event} (hx : ∃ z, RelV L (.dsl .effect [v.event]) (EffectV.own x) z)
    (hreach : x.Reach P) (hbx : OwnEffectV.Rel (PartialBijection.below a0.state.fresh) x x)
    (hcf : ∀ p ∈ L.commutePlaces v.event, CommuteOk L T P v senv coded (ownFits L.count T a0.state x) p) :
    ∀ b, Step.runOwn T a0 x = .ok b → ∃ os, b.own = a0.own ++ os ∧ ∀ y ∈ os, ∃ z, RelV L (.dsl .effect [v.event]) (EffectV.own y) z := by
  obtain ⟨M0, Mw, -, hbase, hM, hsel, hS, hx1, hx2⟩ := commute_model hL hkeys hW hx hx
  obtain ⟨p, hp, ht1, ht2⟩ := commute_kinds senv hx1 hx2
  obtain ⟨_, -, h1⟩ := own_key hx1 ht1 rfl
  obtain ⟨_, -, h2⟩ := own_key hx2 ht2 rfl
  obtain ⟨bq, tq, hq, -, hor⟩ := (hcf p hp).resolve_right fun hap => by
    have hsite := (OwnKey.holds_site h1).trans (OwnKey.holds_site h2).symm
    simp only [Layout.commuteAsk, hsite, ite_true] at hap
    split at hap <;> cases hap
  obtain ⟨o0, -, hbt, -⟩ := commuteQuestions_tys hq
  have hM : ∀ n (h : n < bq.tys.length), VarSorted L bq.tys[n] ((Mw o0.w fun _ => 0).vars n) := by
    rw [hbt]; exact hM o0.w _
  have hsel : LayoutSorted L bq.tys (Mw o0.w fun _ => 0) := by rw [hbt]; exact hsel o0.w _
  have hS := hS o0.w fun _ => 0
  have hbase := hbase o0.w fun _ => 0
  generalize Mw o0.w (fun _ => 0) = M at hM hsel hS hbase
  replace hx1 : RelV L (.dsl .effect [v.event]) (EffectV.own x) (M.vars (commuteVar v)) := by
    rw [hbase _ (by omega)]; exact hx1
  replace hx2 : RelV L (.dsl .effect [v.event]) (EffectV.own x) (M.vars (commuteVar v + 1)) := by
    rw [hbase _ (by omega)]; exact hx2
  replace ht1 : Holds M (.is senv.dE (L.ownCtor v.event p.1) (.var (commuteVar v))) := by
    simpa only [Holds, TTerm.raw, TTerm.raws_eq, Term.denote, TTerm.denote, hbase _ (show commuteVar v < commuteVar v + 2 by omega), TTerm.raw_denote, TTerm.map_raw_denotes, TTerm.denotes_eq_map] using ht1
  replace ht2 : Holds M (.is senv.dE (L.ownCtor v.event p.2) (.var (commuteVar v + 1))) := by
    simpa only [Holds, TTerm.raw, TTerm.raws_eq, Term.denote, TTerm.denote, hbase _ (show commuteVar v + 1 < commuteVar v + 2 by omega), TTerm.raw_denote, TTerm.map_raw_denotes, TTerm.denotes_eq_map] using ht2
  obtain ⟨o, ho, hb, -⟩ := commute_unfold chk hL senv hq hM hsel hS hsupp hW.2 hbx hbx hx1 hx2 ht1 ht2 hreach hreach
  have hR := decode_state hS
  have hfit : Holds M o.codes ∧ ownFits L.count T a0.state x := hor.elim
    (fun h => ⟨(hb h).1, ((commute_fits chk senv hR hinv hqk hx1 hx2 hreach hreach ht1 ht2 ho (hb h).1).1
      (hb h).2).1⟩)
    fun ⟨hpc, hof⟩ => ⟨(commute_codes ho).2 hpc, hof⟩
  exact commute_queued chk senv hR (t1 := .var (commuteVar v)) hx1 hreach ht1 ho hfit.1 hfit.2

/-- A cascade's step keeps every waiting own effect coded where the commute lines speak for it (`queued_at`). -/
theorem coded_step {P : List AnySite} (chk : Checked P T v) (hL : SortedLayout L)
    (senv : ServiceEnv L v (shapes v)) {coded : StateCoded L v}
    {a : Step.Acc v} (hkeys : Step.KeysOk T a.state) (hW : Within L (shapes v) a.state) (hinv : Step.PendingInv P a.state)
    (hsupp : Step.BelowCounter a) (hqk : Step.QueueOk P a)
    (hc : QueueCoded L a) {i : Nat} (hi : i < a.own.length)
    (hcf : ∀ p ∈ L.commutePlaces v.event, CommuteOk L T P v senv coded (ownFits L.count T a.state a.own[i]) p)
    {d : Step.Acc v} (hd : Step.runOwn T { a with own := a.own.eraseIdx i } a.own[i] = .ok d) : QueueCoded L d := by
  have hmem : a.own[i] ∈ a.own := List.getElem_mem hi
  have hq' : Step.QueueOk P { a with own := a.own.eraseIdx i } := fun x hx => hqk x (List.mem_of_mem_eraseIdx hx)
  have hs : Step.StateSupp a.state := fun P hP => (hsupp P hP).state
  obtain ⟨os, hos, hcod⟩ := queued_at chk hL senv (a0 := { a with own := a.own.eraseIdx i }) hkeys hW hinv hs hq'
    (hc _ hmem) (hqk _ hmem) ((hsupp _ (PartialBijection.below_fixes _)).2.2 _ hmem) hcf d hd
  intro y hy
  rw [hos] at hy
  rcases List.mem_append.1 hy with h | h
  · exact hc y (List.mem_of_mem_eraseIdx h)
  · exact hcod y h

end

end Tazuna.Smt
