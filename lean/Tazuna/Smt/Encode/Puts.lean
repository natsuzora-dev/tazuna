import Tazuna.Smt.Encode.CollsThm

/-! What the collection builders mean, and putting a list of entries. -/

namespace Tazuna.Smt

open Tazuna.Ir GrownE

namespace G
variable {T : TypeTable} {M : SolverModel} {L : Layout} {t : TermTable} {ss : List SmtSort}

theorem collOf_keeps {α : Type} (E : α → List Val → Prop) {c : Ty} {item : List Ty} (S : SlotsIn t (item.map L.sort))
    {hs : L.sort c = .dt (L.dtOf c)} : KeepsOk (collOf L T c item S hs) fun X rc => (∀ sv ys,
      SlotsDen X M S.val sv → (∀ p ∈ sv, p.2.length = item.length) → Holds2 E ys sv → X.Holds M rc.2.tm →
      ∃ d n dt sv' ys', collD L T c item = .ok (d, n, dt) ∧ X.den M rc.1.id = slotsVal (L.dtOf c) dt sv' ∧
        sv'.length = n ∧ (∀ p ∈ sv', p.2.length = item.length) ∧ ys'.Perm ys ∧ Holds2 E ys' sv') ∧
      ∀ sv, SlotsDen X M S.val sv → (∀ p ∈ sv, p.2.length = item.length) →
        (X.Holds M rc.2.tm ↔ (occupied sv).length ≤ L.count c) := by
  refine .look fun p hp => .bind .trivial fun h dflt _ => .ofG (.bind (resizeSlots_keeps E _ _ dflt _ _) fun h1 rs hrs =>
    .bind (slotsTerm_keeps _) fun h2 r hr X hX => ?_)
  obtain ⟨d, n, dt⟩ := p
  obtain ⟨h3, h4⟩ := hrs X (h2.trans hX)
  refine ⟨fun sv ys hSd hw hy hc => ?_, fun sv hSd hw => ?_⟩
  · obtain ⟨sv', ys', r1, r2, r3, r4, r5⟩ := h3 M sv ys hSd (by simpa using hw) hy hc
    exact ⟨d, n, dt, sv', ys', hp, hr X hX M sv' r1, r2, by simpa using r3, r4, r5⟩
  · rw [collD_count hp]; exact h4 M sv hSd (by simpa using hw)

theorem emptySlots_keeps (item : List Ty) (n : Nat) : KeepsOk (emptySlots L T item n (t := t)) fun X S =>
    S.val.length = n ∧ ∀ M, ∃ vs, vs.length = item.length ∧ SlotsDen X M S.val (List.replicate n (false, vs)) :=
  .bind .trivial fun _ xs _ => .ofG (.bind (lit_keeps false) fun _ ff hff X hX =>
    ⟨List.length_replicate, fun M => ⟨xs.items.dens X M, by rw [SlotItems.length_dens]; simp,
      empty_den (ff := ff.tm) (fun M => hff X hX M) xs.items n⟩⟩)

/-- Where `f` holds, the slots `S`; else `S'`. Both are as many. -/
def iteSlots : {t : TermTable} → TmIn t .bool → (S S' : List (Slot ss)) → SlotsValid t S → SlotsValid t S' → Grown t (SlotsIn · ss)
  | _, f, a :: S, b :: S', hS, hS' =>
    have h := slotsValid_cons.1 hS
    have h' := slotsValid_cons.1 hS'
    (ite f ⟨a.1.id, h.1.1⟩ ⟨b.1.id, h'.1.1⟩).bind fun h1 c =>
    (itemsIte (f.lift h1) ⟨a.2, h.1.2.le h1⟩ ⟨b.2, h'.1.2.le h1⟩).bind fun h2 xs =>
    (iteSlots (f.lift (h1.trans h2)) S S' (h.2.le (h1.trans h2)) (h'.2.le (h1.trans h2))).bind fun h3 R =>
    .pure ⟨(c.tm, xs.items) :: R.val, slotsValid_cons.2 ⟨⟨c.valid.le (h2.trans h3), xs.valid.le h3⟩, R.valid⟩⟩
  | _, _, [], _, _, _ | _, _, _ :: _, [], _, _ => .pure ⟨[], slotsValid_nil⟩

theorem iteSlots_keeps : {t : TermTable} → (f : TmIn t .bool) → (S S' : List (Slot ss)) → (hS : SlotsValid t S) →
    (hS' : SlotsValid t S') → S.length = S'.length → (iteSlots f S S' hS hS').Keeps fun X R => R.val.length = S'.length ∧
      ∀ M b, X.den M f.id = .bool b → ∀ sv, SlotsDen X M (if b then S else S') sv → SlotsDen X M R.val sv
  | _, f, a :: S, b :: S', hS, hS', hl => by
    rw [iteSlots]
    refine .bind (ite_keeps _ _ _) fun h1 c hc => .bind (itemsIte_keeps _ _ _) fun h2 xs hxs =>
      .bind (iteSlots_keeps _ S S' _ _ (by simpa using hl)) fun h3 R hR X hX => ?_
    have hR := hR X hX
    refine ⟨congrArg (· + 1) hR.1, fun M v hv sv hSd => ?_⟩
    have e1 := hc X (by le_chain) M
    have e2 := hxs X (by le_chain) M
    simp only [TmIn.lift_id, hv, Val.toBool] at e1 e2
    cases v <;> match sv, hSd with
      | _ :: sv, ⟨hf, hx, hSd⟩ => exact ⟨e1.trans hf, e2.trans hx, hR.2 M _ hv sv hSd⟩
  | _, _, [], [], _, _, _ => fun _ _ => ⟨rfl, fun _ b _ _ h => by cases b <;> exact h⟩
  | _, _, [], _ :: _, _, _, h | _, _, _ :: _, [], _, _, h => by simp at h

/-- The slots `S` stand for the table `x`, at `X`. -/
def TabAt {k w : Ty} (M : SolverModel) (L : Layout) (X : TermTable) (S : List (Slot [L.sort k, L.sort w]))
    (x : (Ty.table k w).den T) : Prop :=
  ∃ sv ys, SlotsDen X M S sv ∧ (∀ p ∈ sv, p.2.length = 2) ∧ ys.Perm x.1 ∧ Holds2 (ETab L k w) ys sv

/-- The table `S` with `a ↦ b` where `f` holds; its slots read back from one term, so the next put starts from terms of
one size. Whether it found a slot. -/
def putWhere {sk sv : SmtSort} (eq : EqIn sk t) (d dt : Nat) (f : TmIn t .bool) (S : SlotsIn t [sk, sv]) (a : TmIn t sk)
    (b : TmIn t sv) : Grown t fun u => SlotsIn u [sk, sv] × TmIn u .bool :=
  (putSlots eq S a b).bind fun h1 r =>
  (iteSlots (f.lift h1) r.1.val S.val r.1.valid (S.valid.le h1)).bind fun h2 R =>
  (slotsTerm d dt R).bind fun h3 x => (slotsOf d dt R.val.length [sk, sv] x).bind fun h4 S2 =>
  .pure (S2, r.2.lift (h2.trans (h3.trans h4)))

theorem putWhere_keeps {k w : Ty} {eq : EqIn (L.sort k) t} (heq : EqMeans (T := T) M L k eq.val) (d dt : Nat)
    (f : TmIn t .bool) (S : SlotsIn t [L.sort k, L.sort w]) (a : TmIn t (L.sort k)) (b : TmIn t (L.sort w)) :
    (putWhere eq d dt f S a b).Keeps fun X r => r.1.val.length = S.val.length ∧
      ∀ (x : (Ty.table k w).den T), TabAt M L X S.val x →
        (X.den M f.id = .bool false → TabAt M L X r.1.val x) ∧
        (X.den M f.id = .bool true → ∀ key val, RelV L k key (X.den M a.id) → RelV L w val (X.den M b.id) →
          (X.Holds M r.2.tm ↔ (Builtin.tableInsert (Ty.eqV T k) (Ty.eqV_eq k) key val x).1.length ≤ S.val.length) ∧
          (X.Holds M r.2.tm → TabAt M L X r.1.val (Builtin.tableInsert (Ty.eqV T k) (Ty.eqV_eq k) key val x))) := by
  refine .bind (putSlots_keeps heq S a b) fun h1 r hr => ?_
  have hrl := (hr _ (.refl _)).1
  refine .bind (iteSlots_keeps _ _ _ _ _ hrl) fun h2 R hR => .bind (slotsTerm_keeps _) fun h3 x hx =>
    .bind (slotsOf_keeps _) fun h4 S2 hS2 X hX => ?_
  obtain ⟨-, hput, hfit⟩ := hr X (h2.trans (h3.trans (h4.trans hX)))
  obtain ⟨hRl, hR⟩ := hR X (h3.trans (h4.trans hX))
  obtain ⟨hSl, hS2⟩ := hS2 X hX
  have back : ∀ y : (Ty.table k w).den T, TabAt M L X R.val y → TabAt M L X S2.val y := fun y ⟨sv, ys, h, hw, hp, hh⟩ =>
    ⟨sv, ys, hS2 M sv (hx X (h4.trans hX) M sv h) (slotsDen_length h).symm hw, hw, hp, hh⟩
  refine ⟨hSl.trans hRl, fun y hy => ⟨fun hf => ?_, fun hf key val hk hv => ?_⟩⟩ <;> obtain ⟨sv, ys, hSd, hw, hp, hh⟩ := hy
  · exact back y ⟨sv, ys, hR M false hf sv hSd, hw, hp, hh⟩
  · refine ⟨by rw [slotsDen_length hSd]; exact hfit y sv ys key hSd hp hh hk val, fun hc => ?_⟩
    obtain ⟨sv', ys', h1, -, h2, h3, h4⟩ := hput y sv ys key val hSd hw hp hh hk hv hc
    exact back _ ⟨sv', ys', hR M true hf sv' h1, h2, h3, h4⟩

/-- The table `S` with the entries `P` holds, put in order; whether each found a slot. -/
def putFrom {sk sv : SmtSort} (d dt dp : Nat) : {t : TermTable} → EqIn sk t → SlotsIn t [sk, sv] →
    (P : List (Slot [.dt dp])) → SlotsValid t P → Grown t fun u => SlotsIn u [sk, sv] × TmIn u .bool
  | _, _, S, [], _ => (lit true).bind fun h c => .pure (S.lift h, c)
  | _, eq, S, sl :: P, hP =>
    have hP' := slotsValid_cons.1 hP
    let f : TmIn _ .bool := ⟨sl.1.id, hP'.1.1⟩
    let x := firstT sl hP'.1
    (sel dp 0 0 x).bind fun h1 a => (sel dp 0 1 (x.lift h1)).bind fun h2 b =>
    (putWhere (eq.lift (h1.trans h2)) d dt (f.lift (h1.trans h2)) (S.lift (h1.trans h2)) (a.lift h2) b).bind fun h3 r =>
    have h := h1.trans (h2.trans h3)
    (putFrom d dt dp (eq.lift h) r.1 P (hP'.2.le h)).bind fun h4 q => (lit true).bind fun h5 tr =>
    (ite (f.lift (h.trans (h4.trans h5))) (r.2.lift (h4.trans h5)) tr).bind fun h6 i =>
    (andT i (q.2.lift (h5.trans h6))).bind fun h7 c => .pure (q.1.lift (h5.trans (h6.trans h7)), c)

theorem putFrom_keeps {k w : Ty} (d dt dp : Nat) (hdp : ∃ m, L.find? (.tuple [k, w]) = some (dp, m)) : {t : TermTable} →
    {eq : EqIn (L.sort k) t} → EqMeans (T := T) M L k eq.val → (S : SlotsIn t [L.sort k, L.sort w]) →
    (P : List (Slot [.dt dp])) → (hP : SlotsValid t P) → (putFrom d dt dp eq S P hP).Keeps fun X r =>
      r.1.val.length = S.val.length ∧ ∀ lv pairs (x : (Ty.table k w).den T), SlotsDen X M P lv →
        Holds2 (EBag L (.tuple [k, w])) pairs lv → TabAt M L X S.val x →
        (X.Holds M r.2.tm ↔ insertsFit (Ty.eqV T k) (Ty.eqV_eq k) S.val.length pairs x) ∧
        (X.Holds M r.2.tm → TabAt M L X r.1.val (pairs.foldl (fun t (key, v, ()) =>
          Builtin.tableInsert (Ty.eqV T k) (Ty.eqV_eq k) key v t) x))
  | _, _, _, S, [], _ => .bind (lit_keeps true) fun _ c hc X hX => ⟨rfl, fun lv pairs x hP hpr hx => by
    match lv, hP with
    | [], _ =>
      have : pairs = [] := by cases pairs <;> simp_all [Holds2, occupied, Forall2]
      subst this
      exact ⟨⟨fun _ => trivial, fun _ => congrArg Val.toBool (hc X hX M)⟩, fun _ => hx⟩⟩
  | _, eq, heq, S, (f, x0, ()) :: P, hP => by
    rw [putFrom]
    refine .bind (sel_keeps _) fun h1 a ha => .bind (sel_keeps _) fun h2 b hb =>
      .bind (putWhere_keeps (eq := eq.lift (h1.trans h2)) heq d dt _ _ _ _) fun h3 r hr =>
      .bind (putFrom_keeps d dt dp hdp (eq := eq.lift (h1.trans (h2.trans h3))) heq r.1 P _) fun h4 q hq =>
      .bind (lit_keeps true) fun h5 tr htr => .bind (ite_keeps _ _ _) fun h6 i hi => .bind (andT_holds _ _)
      fun h7 c hc X hX => ?_
    obtain ⟨hrl, hr⟩ := hr X (by le_chain)
    obtain ⟨hql, hq⟩ := hq X (by le_chain)
    refine ⟨hql.trans hrl, fun lv pairs x hPd hpr hx => ?_⟩
    match lv, hPd with
    | (v, vs) :: lv, ⟨hf, hxs, hPd⟩ =>
    have hi := hi X (by le_chain) M
    simp only [TmIn.lift_id, htr X (by le_chain) M] at hi
    have hcc := hc X hX M
    obtain ⟨hr0, hr1⟩ := hr x hx
    have hrl : r.1.val.length = S.val.length := hrl
    cases v with
    | false =>
      have hiT : X.Holds M i.tm := by
        rw [TermTable.Holds, show X.den M i.tm.id = _ from hi, show X.den M _ = _ from hf]; rfl
      have hq := hq lv pairs x hPd (by simpa [Holds2, occupied] using hpr) (hr0 hf)
      rw [hrl] at hq
      exact ⟨hcc.trans ((and_iff_right hiT).trans hq.1), fun h => hq.2 (hcc.1 h).2⟩
    | true =>
      match pairs, hpr with
      | (key, val, ()) :: pairs, ⟨⟨z, hz, he⟩, hrest⟩ =>
        subst hz
        obtain ⟨m, hfd⟩ := hdp
        obtain ⟨d', n', vals, hf', ev, zk, rest, e1, hzk, zv, rest', e2, hzv, e3⟩ := (RelWith_tuple L).1 he
        obtain rfl := find_det hfd hf'
        subst e1 e2
        simp only [RelsMem] at e3; subst e3
        have hx0d : X.den M x0.id = .ctor dp 0 [zk, zv] := by
          simp only [SlotItems.dens, List.cons.injEq] at hxs; rw [hxs.1, ev]
        have hk' : RelV L k key (X.den M a.id) := by
          rw [ha X (by le_chain) M]; simp only [firstT, hx0d]; simpa [SolverModel.sel] using hzk
        have hv' : RelV L w val (X.den M b.id) := by
          rw [hb X (by le_chain) M]; simp only [TmIn.lift_id, firstT, hx0d]; simpa [SolverModel.sel] using hzv
        obtain ⟨hfit, hput⟩ := hr1 hf key val hk' hv'
        have hiT : X.Holds M i.tm ↔ X.Holds M r.2.tm := by
          rw [TermTable.Holds, show X.den M i.tm.id = _ from hi, show X.den M _ = _ from hf]; exact Iff.rfl
        have hq := fun h => hq lv pairs _ hPd hrest (hput h)
        rw [hrl] at hq
        refine ⟨hcc.trans ⟨fun ⟨h1, h2⟩ => ⟨hfit.1 (hiT.1 h1), (hq (hiT.1 h1)).1.1 h2⟩, fun ⟨h1, h2⟩ =>
          ⟨hiT.2 (hfit.2 h1), (hq (hfit.2 h1)).1.2 h2⟩⟩, fun h => ?_⟩
        obtain ⟨h1, h2⟩ := hcc.1 h
        exact (hq (hiT.1 h1)).2 h2

theorem listOf_keeps {a : Ty} (items : TmsIn (L.sort a) t) : KeepsOk (listOf L T a items) fun X rc =>
    (∀ xs : List (a.den T), Forall2 (fun x tm => RelV L a x (X.den M tm.id)) xs items.val → X.Holds M rc.2.tm →
      RelV L (.list a) xs (X.den M rc.1.id)) ∧
    (X.Holds M rc.2.tm ↔ items.val.length ≤ L.count (.list a)) := by
  refine .look fun p hp => .bind .trivial fun h dflt _ => .ofG ?_
  obtain ⟨d, n, dt⟩ := p
  have hn : L.count (.list a) = n := collD_count hp
  dsimp only
  split
  · rename_i hle
    refine .bind (lit_keeps true) fun h1 tr htr => .bind (lit_keeps false) fun h2 ff hff => .bind (slotsTerm_keeps _)
      fun h3 r hr => .bind (lit_keeps true) fun h4 c hc X hX => ?_
    refine ⟨fun xs hx _ => ?_, ⟨fun _ => hn ▸ hle, fun _ => congrArg Val.toBool (hc X hX M)⟩⟩
    let sv := items.val.map (fun tm => (true, [X.den M tm.id])) ++ List.replicate (n - items.val.length) (false, [X.den M dflt.id])
    have hSd := slotsDen_append (items_den (X := X) (M := M) (tr := tr.tm) (htr X (by le_chain) M) items.val)
      (empty_den (ss := [L.sort a]) (T := X) (M := M) (ff := ff.tm) (fun M => hff X (by le_chain) M) (dflt.tm, ())
        (n - items.val.length))
    refine (RelWith_list L).2 ⟨d, n, dt, sv, collD_coll hp, by simp [sv]; omega, ?_, ?_, ?_⟩
    · refine (hr X (by le_chain) M sv hSd).trans ?_
      rw [collD_dtOf hp]
    · intro p hp
      simp only [sv, List.mem_append, List.mem_map, List.mem_replicate] at hp
      rcases hp with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    · show Forall2 _ xs (occupied sv)
      rw [show occupied sv = items.val.map fun tm => [X.den M tm.id] by
        simp [sv, occupied, List.filterMap_append, List.filterMap_map, Function.comp_def]]
      exact items_ebag hx
  · rename_i hle
    refine .bind (Q' := fun _ _ => True) (fun _ _ => trivial) fun _ r _ => .bind (lit_keeps false) fun _ c hc X hX => ?_
    have hno : ¬X.Holds M c.tm := by rw [TermTable.Holds, show X.den M c.tm.id = _ from hc X hX M]; simp [Val.toBool]
    exact ⟨fun _ _ h => (hno h).elim, ⟨fun h => (hno h).elim, fun h => (hle (hn ▸ h)).elim⟩⟩

/-- Whether `key` is in the table `x`, and its value there, else some value. -/
def lookupCode (L : Layout) (T : TypeTable) (k v : Ty) (x : TmIn t (L.sort (.table k v))) (key : TmIn t (L.sort k)) :
    GrownE t fun u => TmIn u .bool × TmIn u (L.sort v) :=
  look (collD L T (.table k v) [k, v]) fun (_, n, dt) _ =>
  bindE (eqFn L T k) fun h1 eq => bindE (orGap (lacks T v) (defaultT L T v)) fun h2 dv =>
  ofG ((slotsOf (L.dtOf (.table k v)) dt n [L.sort k, L.sort v] (x.lift (h1.trans h2))).bind fun h3 S =>
    lookupT (eq.lift (h2.trans h3)) (key.lift (h1.trans (h2.trans h3))) (dv.lift h3) S)

theorem lookupCode_keeps {k v : Ty} (x : TmIn t (L.sort (.table k v))) (key : TmIn t (L.sort k)) :
    KeepsOk (lookupCode L T k v x key) fun X r => ∀ (y : (Ty.table k v).den T) kv, RelV L (.table k v) y (X.den M x.id) →
      RelV L k kv (X.den M key.id) → X.den M r.1.id = .bool (lookupBy (Ty.deq T k) kv y.1).isSome ∧
        ∀ val, lookupBy (Ty.deq T k) kv y.1 = some val → RelV L v val (X.den M r.2.id) := by
  refine .look fun p hp => .bind (eqFn_keeps (M := M) k) fun h1 eq heq => .bind .trivial fun h2 dv _ =>
    .ofG (.bind (slotsOf_keeps _) fun h3 S hS => ?_)
  obtain ⟨hc, he⟩ := heq _ (.refl _)
  refine (lookupT_keeps (eq := eq.lift (h2.trans h3)) he hc _ _ _).mono fun X hX h y kv hy hk => ?_
  obtain ⟨sv, ys, e, hl, hw, hperm, hh⟩ := table_val hy hp
  exact h y kv sv ys ((hS X ((Grown.le _).trans hX)).2 M sv e hl hw) hperm hh hk
end G
end Tazuna.Smt
