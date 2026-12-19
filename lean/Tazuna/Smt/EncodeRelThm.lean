import Tazuna.Smt.EncodeRel
import Tazuna.Semantics.Equivariance

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {M : SolverModel} {L : Layout}

theorem relAlts_inj (d : Nat) : (k : Nat) → {vs : List (Alt Ty)} → (v : Fin vs.length) → (y : Ty.dens T (vs.get v).tys) →
    (vals : List Val) → RelVs L (vs.get v).tys y vals → RelAlts L d k vs (Alts.inj v y) (.ctor d (k + v.val) vals)
  | k, ⟨_, fs⟩ :: _, ⟨0, _⟩, y, vals, h => ⟨_, rfl, h⟩
  | k, _ :: _, ⟨j + 1, hj⟩, y, vals, h => by
    have := relAlts_inj d (k + 1) (vs := _) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ y vals h
    simp only [Alts.inj, RelAlts, RelWithAlts]
    rw [show k + (j + 1) = k + 1 + j by omega]
    exact this

theorem relAlts_view (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (x : Ty.alts T vs) → (w : Val) →
    RelAlts L d k vs x w →
    ∃ vals, w = .ctor d (k + (Alts.view x).1.val) vals ∧ RelVs L (vs.get (Alts.view x).1).tys (Alts.view x).2 vals
  | k, _ :: _, .inl _, _, ⟨vals, e, h⟩ => ⟨vals, by simpa [Alts.view] using e, h⟩
  | k, _ :: vs, .inr y, w, h => by
    obtain ⟨vals, e, hv⟩ := relAlts_view d (k + 1) vs y w h
    refine ⟨vals, ?_, ?_⟩
    · rcases hvy : Alts.view y with ⟨⟨j, hj⟩, z⟩
      rw [hvy] at e
      simp only [Alts.view, hvy]; rw [e]; congr 1; simp only [Fin.val_succ] at *; omega
    · simp only [Alts.view]; exact hv

theorem relAlts_proj (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (x : Ty.alts T vs) → (w : Val) →
    RelAlts L d k vs x w → (v : Fin vs.length) →
    ∃ j vals, w = .ctor d j vals ∧ (j = k + v.val ↔ (Alts.proj x v).isSome) ∧
      ∀ y, Alts.proj x v = some y → RelVs L (vs.get v).tys y vals
  | k, _ :: _, .inl _, _, ⟨vals, e, h⟩, ⟨0, _⟩ =>
    ⟨k, vals, e, iff_of_true (by simp) rfl, fun y hy => by cases hy; exact h⟩
  | k, _ :: _, .inl _, _, ⟨vals, e, _⟩, ⟨j + 1, _⟩ =>
    ⟨k, vals, e, iff_of_false (by simp) (fun hh => nomatch hh), fun y hy => nomatch hy⟩
  | k, _ :: vs, .inr y, w, h, ⟨0, _⟩ => by
    obtain ⟨vals, e, _⟩ := relAlts_view d (k + 1) vs y w h
    exact ⟨_, vals, e, iff_of_false (by simp; omega) (fun hh => nomatch hh), fun y hy => nomatch hy⟩
  | k, _ :: vs, .inr y, w, h, ⟨j + 1, hj⟩ => by
    obtain ⟨i, vals, e, hi, hv⟩ := relAlts_proj d (k + 1) vs y w h ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    refine ⟨i, vals, e, ?_, fun z hz => hv z hz⟩
    rw [show k + (j + 1) = k + 1 + j by omega]
    exact hi

theorem selItems_made {d k : Nat} {x : Tm (.dt d)} : {st : Interning} → x.Valid st.tab → (ts : List Ty) → (j : Nat) →
    Made st (selItems (L := L) d k x ts j st) fun X r =>
      r.Valid X ∧ ∀ M, r.dens X M = (List.range' j ts.length).map fun i => M.sel d k i (X.den M x.id)
  | _, _, [], _ => Made.pure' fun _ _ => ⟨trivial, fun _ => rfl⟩
  | st, hx, t :: ts, j => by
    simp only [selItems]
    refine Made.bind' (B.sel_made (s := L.sort t) (k := k) (j := j) hx) fun a st1 h1 ha => ?_
    refine Made.bind' (selItems_made (hx.le h1) ts (j + 1)) fun r st2 h2 hr => ?_
    refine Made.pure' fun X hX => ⟨⟨(ha X (h2.trans hX)).1, (hr X hX).1⟩, fun M => ?_⟩
    simp only [SlotItems.dens, (ha X (h2.trans hX)).2 M, (hr X hX).2 M, List.length_cons, List.range'_succ,
      List.map_cons]

theorem selItems_ctor {ts : List Ty} {d k : Nat} {x : Tm (.dt d)} {X : TermTable} {r : SlotItems (ts.map L.sort)}
    (hr : ∀ M, r.dens X M = (List.range' 0 ts.length).map fun i => M.sel d k i (X.den M x.id))
    {vals : List Val} (hx : X.den M x.id = .ctor d k vals) (hl : ts.length = vals.length) : r.dens X M = vals := by
  rw [hr M, hx, sels_ctor M 0 ts.length (by omega), List.drop_zero]

theorem fieldT_made {s : SmtSort} (d j : Nat) {x : Tm (.dt d)} : (k n : Nat) → {st : Interning} → x.Valid st.tab →
    Made st ((fieldT (s := s) d j x k n) st) fun X r => r.Valid X ∧ ∀ M i vals w,
      X.den M x.id = .ctor d i vals → vals[j]? = some w → k ≤ i → i ≤ k + n → X.den M r.id = w
  | k, 0, st, hx => (B.sel_made (s := s) (k := k) (j := j) hx).mono fun X r _ h => ⟨h.1, fun M i vals w he hw h1 h2 => by
      have : i = k := by omega
      subst this
      obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hw
      rw [h.2, he, SolverModel.sel_self M hl]⟩
  | k, n + 1, st, hx => by
    simp only [fieldT]
    refine Made.bind' (B.is_made (k := k) hx) fun c st1 h1 hc => ?_
    refine Made.bind' (B.sel_made (s := s) (k := k) (j := j) (hx.le h1)) fun a st2 h2 ha => ?_
    refine Made.bind' (fieldT_made d j (k + 1) n ((hx.le h1).le h2)) fun b st3 h3 hb => ?_
    refine (B.ite_made ((hc _ (h2.trans h3)).1) (ha _ h3).1 (hb _ (TermTable.Le.refl _)).1).mono fun X r hX h => ⟨h.1, ?_⟩
    have e := (Made.le (B.ite_made ((hc _ (h2.trans h3)).1) (ha _ h3).1 (hb _ (TermTable.Le.refl _)).1)).trans hX
    intro M i vals w he hw hk1 hk2
    rw [h.2, (hc X (h2.trans (h3.trans e))).2 M, (ha X (h3.trans e)).2 M, he]
    by_cases hk : i = k
    · subst hk
      obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hw
      simp [Val.is, Val.toBool, SolverModel.sel_self M hl]
    · have : (i == k) = false := by simpa using hk
      simp only [Val.is, BEq.rfl, Bool.true_and, this, Val.toBool, Bool.false_eq_true, ite_false]
      exact (hb X e).2 M i vals w he hw (by omega) (by omega)

theorem adtCtor_made {st : Interning} {i : Nat} {args : List Ty} (v : Fin (TypeDecl.altsAt T i args).length)
    {fs : List (Σ s, Tm s)} (hfs : st.tab.AllValid fs) :
    Made st ((adtCtor L T i args v.val fs).run st) fun X e => ∀ t, e = .ok t → t.Valid X ∧ ∀ M
      (y : Ty.dens T ((TypeDecl.altsAt T i args).get v).tys),
      RelVs L ((TypeDecl.altsAt T i args).get v).tys y (X.dens M fs) →
      RelV L (.adt i args) (Adt.ofAlts (Alts.inj v y)) (X.den M t.id) := by
  unfold adtCtor
  split
  · rename_i d n hf
    have hc := B.ctor_made (d := d) (k := v.val) hfs
    refine ⟨hc.1, fun X hX t ht => ?_⟩
    cases ht
    have hc' := hc.2 X hX
    refine ⟨by simp only [Tm.ofFound]; exact hc'.1.cast _, fun M y hy => (RelWith_adt L).2 ⟨d, n, hf, ?_⟩⟩
    rw [Adt.toAlts_ofAlts]
    simp only [Tm.ofFound, Tm.cast_id]
    erw [hc'.2 M]
    simpa [RelAlts] using relAlts_inj (L := L) d 0 v y _ hy
  · exact Made.pure' fun _ _ t ht => nomatch ht

theorem ctorOf_made {st : Interning} {i : Nat} {args : List Ty} (v : Fin (TypeDecl.altsAt T i args).length)
    {fs : List (Σ s, Tm s)} (hfs : st.tab.AllValid fs) :
    Made st ((ctorOf L T (.adt i args) v.val fs).run st) fun X e => ∀ t, e = .ok t → t.Valid X ∧ ∀ M
      (y : Ty.dens T ((TypeDecl.altsAt T i args).get v).tys),
      RelVs L ((TypeDecl.altsAt T i args).get v).tys y (X.dens M fs) →
      RelV L (.adt i args) (Adt.ofAlts (Alts.inj v y)) (X.den M t.id) :=
  adtCtor_made v hfs

theorem adtView_den {i : Nat} {args : List Ty} (v : Fin (TypeDecl.altsAt T i args).length) (F : Found L (.adt i args))
    {X : TermTable} (s : Tm (L.sort (.adt i args))) (x : (Ty.adt i args).den T)
    (hx : RelV L (.adt i args) x (X.den M s.id)) :
    (X.den M s.id).is F.d v = (Alts.proj (Adt.toAlts x) v).isSome ∧
      ∀ y, Alts.proj (Adt.toAlts x) v = some y → ∃ vals, X.den M s.id = .ctor F.d v vals ∧
        RelVs L ((TypeDecl.altsAt T i args).get v).tys y vals := by
  obtain ⟨d, n, hf, hr⟩ := (RelWith_adt L).1 hx
  obtain ⟨d', n', hF⟩ := F
  obtain ⟨rfl, rfl⟩ : d = d' ∧ n = n' := by simpa using hf.symm.trans hF
  obtain ⟨j, vals, e, hiff, hv⟩ := relAlts_proj d 0 _ (Adt.toAlts x) _ hr v
  rw [Nat.zero_add] at hiff
  refine ⟨?_, fun y hy => ?_⟩
  · rw [e]
    cases hp : (Alts.proj (Adt.toAlts x) v).isSome
    · have : j ≠ v.val := fun hj => by rw [hiff.1 hj] at hp; cases hp
      simpa [Val.is] using this
    · simpa [Val.is] using hiff.2 hp
  · have hj : j = v.val := hiff.2 (by simp [hy])
    subst hj
    exact ⟨vals, e, hv y hy⟩

theorem relVs_length : {ts : List Ty} → (y : Ty.dens T ts) → (vals : List Val) → RelVs L ts y vals →
    vals.length = ts.length
  | [], _, _, h => by simp only [RelVs, RelWiths, RelsMem] at h; simp [h]
  | _ :: _, (_, _), _, ⟨_, _, e, _, h⟩ => by subst e; simp [relVs_length _ _ h]

theorem relVs_field : {ts : List Ty} → {t : Ty} → (y : Ty.dens T ts) → (vals : List Val) → RelVs L ts y vals →
    (k : Nat) → (h : ts[k]? = some t) → ∃ w, vals[k]? = some w ∧ RelV L t (Dens.field y k h) w
  | [], _, _, _, _, _, h => nomatch h
  | _ :: _, _, (_, _), _, ⟨v, _, e, h1, _⟩, 0, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h e; exact ⟨v, rfl, h1⟩
  | _ :: _, _, (_, _), _, ⟨_, _, e, _, h2⟩, k + 1, h => by
    subst e
    obtain ⟨w, hw, hr⟩ := relVs_field _ _ h2 k (by simpa using h)
    exact ⟨w, by simpa using hw, hr⟩

theorem relVs_get : {ts : List Ty} → (y : Ty.dens T ts) → (vals : List Val) → RelVs L ts y vals →
    (k : Fin ts.length) → ∃ w, vals[k.val]? = some w ∧ RelV L (ts.get k) (Dens.get y k) w
  | _ :: _, (_, _), _, ⟨v, _, e, h1, _⟩, ⟨0, _⟩ => by subst e; exact ⟨v, rfl, h1⟩
  | _ :: _, (_, _), _, ⟨_, _, e, _, h2⟩, ⟨k + 1, hk⟩ => by
    subst e
    obtain ⟨w, hw, hr⟩ := relVs_get _ _ h2 ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    exact ⟨w, by simpa using hw, hr⟩


open TermTable in
theorem found_view_valid {t : Ty} (F : Found L t) {X : TermTable} {s : Tm (L.sort t)}
    {hs : L.sort t = .dt (L.dtOf t)} (h : s.Valid X) : (F.view s hs).Valid X :=
  Tm.Valid.cast _ h

open TermTable

mutual
theorem encodePat_made {t : Ty} {Δ : List Ty} : (p : Pat T t Δ) → {st : Interning} → (s : Code L t) →
    Code.Valid st.tab t s → MadeOk st ((encodePat L p s).run st) fun X r =>
      r.1.Valid X ∧ Codes.Valid X Δ r.2 ∧ (∀ x, Rel M L st.tab t x s →
        X.den M r.1.id = .bool (p.match x).isSome ∧ ∀ δ, p.match x = some δ → Rels M L X Δ δ r.2) ∧
      (t.isFn = false → ∀ u ∈ Δ, u.isFn = false) ∧ ∀ x φ, FRel M L st.tab t x φ s → ∀ δ, p.match x = some δ →
        FRels M L X Δ δ (p.fts φ) r.2
  | .wild, st, _, _ => by
    simp only [encodePat]
    exact MadeOk.bind (MadeOk.ofB tt_made) fun a _ _ ha => MadeOk.pure fun X hX =>
      ⟨(ha X hX).1, trivial, fun _ _ => ⟨(ha X hX).2 M, fun _ _ => trivial⟩, by simp, fun _ _ _ _ _ => trivial⟩
  | .bind, st, s, hs => by
    simp only [encodePat]
    exact MadeOk.bind (MadeOk.ofB tt_made) fun a st' h1 ha => MadeOk.pure fun X hX =>
      ⟨(ha X hX).1, ⟨hs.le (h1.trans hX), trivial⟩, fun x hx =>
        ⟨(ha X hX).2 M, fun δ hδ => by cases hδ; exact ⟨Rel.le (h1.trans hX) hx, trivial⟩⟩,
        fun h u hu => by simp at hu; exact hu ▸ h,
        fun _ _ hf δ hδ => by cases hδ; exact ⟨FRel.le (h1.trans hX) hf, trivial⟩⟩
  | .int n, st, s, hs => by
    simp only [encodePat]
    refine MadeOk.bind (MadeOk.ofB (B.int_made n)) fun i st1 h1 hi => ?_
    refine MadeOk.bind (MadeOk.ofB (B.eq_made ((hs s rfl).le h1) (hi _ (TermTable.Le.refl _)).1)) fun e st2 h2 he => ?_
    refine MadeOk.pure fun X hX => ⟨(he X hX).1, trivial, fun x hx => ⟨?_, fun _ _ => trivial⟩, by simp,
      fun _ _ _ _ _ => trivial⟩
    have hv := hx.2
    simp only [RelV, RelWith] at hv
    rw [(he X hX).2 M, den_le (h1.trans (h2.trans hX)) M hx.1.1, hv, (hi X (h2.trans hX)).2 M]
    simp only [Pat.match]
    show Val.bool (Val.beq (.int x) (.int n)) = _
    cases hb : (@BEq.beq Int _ x n)
    · simp [Val.beq, hb]
    · simp [Val.beq, hb]; rfl
  | .str lit, st, s, hs => by
    simp only [encodePat]
    refine MadeOk.bind (MadeOk.ofB (B.str_made lit)) fun i st1 h1 hi => ?_
    refine MadeOk.bind (MadeOk.ofB (B.eq_made ((hs s rfl).le h1) (hi _ (TermTable.Le.refl _)).1)) fun e st2 h2 he => ?_
    refine MadeOk.pure fun X hX => ⟨(he X hX).1, trivial, fun x hx => ⟨?_, fun _ _ => trivial⟩, by simp,
      fun _ _ _ _ _ => trivial⟩
    have hv := (RelWith_str L).1 hx.2
    rw [(he X hX).2 M, den_le (h1.trans (h2.trans hX)) M hx.1.1, hv, (hi X (h2.trans hX)).2 M]
    obtain ⟨x, hxd⟩ := x
    obtain ⟨lit, hl⟩ := lit
    simp only [Pat.match]
    show Val.bool (Val.beq (.str ⟨x, hxd⟩) (.str ⟨lit, hl⟩)) = _
    by_cases hb : x = lit
    · subst hb; simp [Val.beq]; rfl
    · have : (@BEq.beq Str _ ⟨x, hxd⟩ ⟨lit, hl⟩) = false := by simp [hb]
      simp [Val.beq, hb, this]
  | .bool b, st, s, hs => by
    simp only [encodePat]
    cases b
    · refine MadeOk.bind (MadeOk.ofB (B.not_made (hs s rfl))) fun e st1 h1 he => MadeOk.pure fun X hX =>
        ⟨(he X hX).1, trivial, fun x hx => ⟨?_, fun _ _ => trivial⟩, by simp, fun _ _ _ _ _ => trivial⟩
      have hv := hx.2
      simp only [RelV, RelWith] at hv
      rw [(he X hX).2 M, den_le (h1.trans hX) M hx.1.1, hv]
      cases x <;> simp [Pat.match, Ty.toBool, Val.toBool, Option.isSome]
    · refine MadeOk.bind (MadeOk.pure (P := fun _ r => r = s) fun _ _ => rfl) fun e st1 h1 he => MadeOk.pure fun X hX =>
        ⟨?_, trivial, fun x hx => ⟨?_, fun _ _ => trivial⟩, by simp, fun _ _ _ _ _ => trivial⟩
      · rw [he X hX]; exact (hs s rfl).le (h1.trans hX)
      · have hv := hx.2
        simp only [RelV, RelWith] at hv
        rw [he X hX, den_le (h1.trans hX) M hx.1.1, hv]
        cases x <;> simp [Pat.match, Ty.toBool, Option.isSome]
  | @Pat.tuple _ ts _ ps, st, s, hs => by
    simp only [encodePat]
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ _ => True) fun _ _ _ _ => trivial) fun F st1 h1 _ => ?_
    have hsv := found_view_valid (L := L) F (hs := rfl) ((hs s rfl).le h1)
    refine MadeOk.bind (MadeOk.ofB (selItems_made (k := 0) hsv ts 0)) fun xs st2 h2 hxs => ?_
    refine MadeOk.bind (MadeOk.ofExcept (P := fun X fs => Codes.ofItems? ts xs = some fs) fun fs h _ _ => ?_)
      fun fs st3 h3 hfs => ?_
    · revert h; cases Codes.ofItems? _ xs <;> simp [need]
    refine (encodePats_made ps fs (codes_valid_ofItems (hfs _ (TermTable.Le.refl _)) (hxs _ h3).1)).mono
      fun X r hX h => ⟨h.1, h.2.1, fun x hx => h.2.2.1 x ?_,
        fun _ => h.2.2.2 (ofItems_notFn (hfs _ (TermTable.Le.refl _))),
        fun _ _ _ δ _ => frels_of_notFn (h.2.2.2 (ofItems_notFn (hfs _ (TermTable.Le.refl _)))) δ _ _⟩
    obtain ⟨d, n, vals, hf, e, hv⟩ := (RelWith_tuple L).1 hx.2
    obtain ⟨d', n', hF⟩ := F
    obtain ⟨rfl, rfl⟩ : d = d' ∧ n = n' := by simpa using hf.symm.trans hF
    have hl := relVs_length _ _ hv
    refine rels_ofItems (hfs _ (TermTable.Le.refl _)) x (hxs _ h3).1 ?_
    rw [selItems_ctor (hxs _ h3).2 (by simp [Found.view]; rw [den_le (h1.trans (h2.trans h3)) M hx.1.1]; exact e)
      hl.symm]
    exact hv
  | @Pat.ctor _ i args _ v ps, st, s, hs => by
    simp only [encodePat]
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ _ => True) fun _ _ _ _ => trivial) fun F st1 h1 _ => ?_
    have hsv := found_view_valid (L := L) F (hs := rfl) ((hs s rfl).le h1)
    refine MadeOk.bind (MadeOk.ofB (selItems_made (k := v.val) hsv _ 0)) fun xs st2 h2 hxs => ?_
    refine MadeOk.bind (MadeOk.ofExcept (P := fun X fs => Codes.ofItems? _ xs = some fs) fun fs h _ _ => ?_)
      fun fs st3 h3 hfs => ?_
    · revert h; cases Codes.ofItems? _ xs <;> simp [need]
    refine MadeOk.bind (encodePats_made ps fs (codes_valid_ofItems (hfs _ (TermTable.Le.refl _)) (hxs _ h3).1))
      fun r st4 h4 hr => ?_
    obtain ⟨m', δ⟩ := r
    dsimp only
    have e34 := h2.trans (h3.trans h4)
    refine MadeOk.bind (MadeOk.ofB (B.is_made (d := F.d) (k := v.val) (hsv.le e34))) fun c st5 h5 hc => ?_
    refine MadeOk.bind (MadeOk.ofB (B.andT_made (hc _ (TermTable.Le.refl _)).1 ((hr _ h5).1))) fun m st6 h6 hm => ?_
    have hnf := (hr _ (TermTable.Le.refl _)).2.2.2 (ofItems_notFn (hfs _ (TermTable.Le.refl _)))
    refine MadeOk.pure fun X hX => ⟨(hm X hX).1, (hr X (h5.trans (h6.trans hX))).2.1, fun x hx => ?_,
      fun _ => hnf, fun _ _ _ δ _ => frels_of_notFn hnf δ _ _⟩
    have hX6 := h6.trans hX
    have hX5 := h5.trans hX6
    have hrel : RelV L (.adt i args) x (X.den M s.id) := by
      rw [den_le (h1.trans (e34.trans hX5)) M hx.1.1]; exact hx.2
    obtain ⟨hm0, hfields⟩ := adtView_den v F s x hrel
    have hcv : X.den M c.id = .bool ((X.den M s.id).is F.d v) := (hc X hX6).2 M
    rw [hm0] at hcv
    simp only [Pat.match]
    cases hp : Alts.proj (Adt.toAlts x) v with
    | none =>
      rw [hp] at hcv
      exact ⟨(hm X hX).2.2 M hcv, fun _ hδ => by simp at hδ⟩
    | some y =>
      rw [hp] at hcv
      obtain ⟨vals, e, hv⟩ := hfields y hp
      have hl := relVs_length _ _ hv
      have hy : Rels M L st3.tab _ y fs := by
        refine rels_ofItems (hfs _ (TermTable.Le.refl _)) y (hxs _ h3).1 ?_
        rw [selItems_ctor (hxs _ h3).2 (by
          simp [Found.view]; rw [← den_le (h4.trans hX5) M ((hs s rfl).le (h1.trans (h2.trans h3))).1]; exact e) hl.symm]
        exact hv
      obtain ⟨h1', h2'⟩ := (hr X hX5).2.2.1 y hy
      refine ⟨?_, fun δ' hδ => h2' δ' (by simpa using hδ)⟩
      rw [(hm X hX).2.1 M _ _ hcv h1']
      simp
  | .as p, st, s, hs => by
    simp only [encodePat]
    refine MadeOk.bind (encodePat_made p s hs) fun r st1 h1 hr => ?_
    obtain ⟨m, δ⟩ := r
    dsimp only
    refine MadeOk.pure fun X hX => ?_
    obtain ⟨hv, hδv, hd, hn, hfd⟩ := hr X hX
    refine ⟨hv, codes_valid_append hδv ⟨hs.le (h1.trans hX), trivial⟩, fun x hx => ?_, fun h u hu => ?_,
      fun x φ hf δ hδ => ?_⟩
    rotate_left
    · rcases List.mem_append.1 hu with hu | hu
      · exact hn h u hu
      · simp at hu; exact hu ▸ h
    · simp only [Pat.match, Option.map_eq_some_iff] at hδ
      obtain ⟨a, ha, rfl⟩ := hδ
      exact frels_append _ _ _ _ _ _ (hfd x φ hf a ha) ⟨FRel.le (h1.trans hX) hf, trivial⟩
    obtain ⟨hm, hd⟩ := hd x hx
    refine ⟨by simpa [Pat.match] using hm, fun δ hδ => ?_⟩
    simp only [Pat.match, Option.map_eq_some_iff] at hδ
    obtain ⟨a, ha, rfl⟩ := hδ
    exact rels_append _ _ _ _ (hd a ha) ⟨Rel.le (h1.trans hX) hx, trivial⟩
theorem encodePats_made {ts : List Ty} {Δ : List Ty} : (ps : Pats T ts Δ) → {st : Interning} → (ss : Codes L ts) →
    Codes.Valid st.tab ts ss → MadeOk st ((encodePats L ps ss).run st) fun X r =>
      r.1.Valid X ∧ Codes.Valid X Δ r.2 ∧ (∀ xs, Rels M L st.tab ts xs ss →
        X.den M r.1.id = .bool (ps.match xs).isSome ∧ ∀ δ, ps.match xs = some δ → Rels M L X Δ δ r.2) ∧
      ((∀ u ∈ ts, u.isFn = false) → ∀ u ∈ Δ, u.isFn = false)
  | .nil, st, (), _ => by
    simp only [encodePats]
    exact MadeOk.bind (MadeOk.ofB tt_made) fun a _ _ ha => MadeOk.pure fun X hX =>
      ⟨(ha X hX).1, trivial, fun _ _ => ⟨(ha X hX).2 M, fun _ _ => trivial⟩, by simp⟩
  | .cons p ps, st, (s, ss), ⟨hs, hss⟩ => by
    simp only [encodePats]
    refine MadeOk.bind (encodePat_made p s hs) fun r1 st1 h1 hr1 => ?_
    obtain ⟨m1, δ1⟩ := r1
    dsimp only
    refine MadeOk.bind (encodePats_made ps ss (hss.le h1)) fun r2 st2 h2 hr2 => ?_
    obtain ⟨m2, δ2⟩ := r2
    dsimp only
    refine MadeOk.bind (MadeOk.ofB (B.andT_made (hr1 _ h2).1 (hr2 _ (TermTable.Le.refl _)).1)) fun m st3 h3 hm => ?_
    refine MadeOk.pure fun X hX => ⟨(hm X hX).1,
      codes_valid_append (hr1 X (h2.trans (h3.trans hX))).2.1 (hr2 X (h3.trans hX)).2.1, fun xs hxs => ?_,
      fun h u hu => ?_⟩
    rotate_left
    · rcases List.mem_append.1 hu with hu | hu
      · exact (hr1 X (h2.trans (h3.trans hX))).2.2.2.1 (h _ (by simp)) u hu
      · exact (hr2 X (h3.trans hX)).2.2.2 (fun u hu => h u (by simp [hu])) u hu
    obtain ⟨x, xs⟩ := xs
    obtain ⟨hx, hxs⟩ := hxs
    obtain ⟨a1, b1⟩ := (hr1 X (h2.trans (h3.trans hX))).2.2.1 x hx
    obtain ⟨a2, b2⟩ := (hr2 X (h3.trans hX)).2.2.1 xs (Rels.le h1 hxs)
    refine ⟨?_, fun δ hδ => ?_⟩
    · rw [(hm X hX).2.1 M _ _ a1 a2]
      simp only [Pats.match]
      cases p.match x <;> cases ps.match xs <;> rfl
    · simp only [Pats.match, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hδ
      obtain ⟨a, ha, b, hb, rfl⟩ := hδ
      exact rels_append _ _ _ _ (b1 a ha) (b2 b hb)
end

theorem altsRelMem_index {D : Dsl → List Ty → Carrier} (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) →
    (x : (Ty.semAltsWith D T vs).1) → (w : Val) →
    (r : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → (Ty.semWith D T t).1 → Val → Prop) →
    AltsRelMem d k vs x w r → ∃ j vals, w = .ctor d j vals ∧ k ≤ j
  | k, _ :: _, .inl _, _, _, ⟨vals, e, _⟩ => ⟨k, vals, e, Nat.le_refl k⟩
  | k, _ :: vs, .inr y, w, r, h => by
    obtain ⟨j, vals, e, hj⟩ := altsRelMem_index d (k + 1) vs y w _ h
    exact ⟨j, vals, e, by omega⟩

theorem relAlts_index (d : Nat) (k : Nat) (vs : List (Alt Ty)) (x : Ty.alts T vs) (w : Val)
    (h : RelAlts L d k vs x w) : ∃ j vals, w = .ctor d j vals ∧ k ≤ j :=
  altsRelMem_index d k vs x w _ h

theorem ofNat_beq (x y : Nat) : (Int.ofNat x == Int.ofNat y) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨Int.ofNat.inj, congrArg _⟩

/-- Two tuples related item by item to value lists: the lists are `==` exactly when the tuples are, given it per
item. -/
theorem relsMem_beq {D : Dsl → List Ty → Carrier} : (ts : List Ty) →
    (r : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → Val → Prop) →
    (∀ t (h : t ∈ ts) x y vx vy, r t h x vx → r t h y vy → Val.beq vx vy = (Ty.semWith D T t).2 x y) →
    (x y : (Ty.semsWith D T ts).1) → (vx vy : List Val) → RelsMem ts x vx r → RelsMem ts y vy r →
    Val.beqs vx vy = (Ty.semsWith D T ts).2 x y
  | [], _, _, _, _, _, _, hx, hy => by simp only [RelsMem] at hx hy; subst hx hy; rfl
  | t :: ts, r, ih, (x, xs), (y, ys), _, _, ⟨v, vs, ex, hx, hxs⟩, ⟨w, ws, ey, hy, hys⟩ => by
    subst ex ey
    show (Val.beq v w && Val.beqs vs ws) = _
    rw [ih t _ x y v w hx hy, relsMem_beq ts _ (fun u hu => ih u (List.mem_cons_of_mem _ hu)) xs ys vs ws hxs hys]
    rfl

/-- Two variants' values related to constructor values: `==` on the values is `==` on the variants, given it per
field. -/
theorem altsRelMem_beq {D : Dsl → List Ty → Carrier} (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) →
    (r : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → (Ty.semWith D T t).1 → Val → Prop) →
    (∀ a (ha : a ∈ vs) t (ht : t ∈ a.tys) x y vx vy, r a ha t ht x vx → r a ha t ht y vy →
      Val.beq vx vy = (Ty.semWith D T t).2 x y) →
    (x y : (Ty.semAltsWith D T vs).1) → (vx vy : Val) → AltsRelMem d k vs x vx r → AltsRelMem d k vs y vy r →
    Val.beq vx vy = (Ty.semAltsWith D T vs).2 x y
  | k, a :: _, r, ih, .inl x, .inl y, _, _, ⟨va, ex, hx⟩, ⟨vb, ey, hy⟩ => by
    subst ex ey
    simp only [Val.beq, BEq.rfl, Bool.true_and]
    exact relsMem_beq a.tys _ (ih a List.mem_cons_self) x y va vb hx hy
  | k, _ :: vs, r, ih, .inr x, .inr y, vx, vy, hx, hy =>
    altsRelMem_beq d (k + 1) vs _ (fun b hb => ih b (List.mem_cons_of_mem _ hb)) x y vx vy hx hy
  | k, _ :: vs, r, _, .inl _, .inr y, _, vy, ⟨a, ex, _⟩, hy => by
    obtain ⟨j, b, ey, hj⟩ := altsRelMem_index d (k + 1) vs y vy _ hy
    subst ex ey
    have : (k == j) = false := by simp; omega
    simp [Val.beq, this, Ty.semAltsWith_cons, Carrier.sum]
  | k, _ :: vs, r, _, .inr x, .inl _, vx, _, hx, ⟨b, ey, _⟩ => by
    obtain ⟨j, a, ex, hj⟩ := altsRelMem_index d (k + 1) vs x vx _ hx
    subst ex ey
    have : (j == k) = false := by simp; omega
    simp [Val.beq, this, Ty.semAltsWith_cons, Carrier.sum]

theorem toBool_ofBool (b : Bool) : Ty.toBool (Ty.ofBool (T := T) b) = b := by cases b <;> rfl

theorem find_det {t : Ty} {d n d' n' : Nat} (h : L.find? t = some (d, n)) (h' : L.find? t = some (d', n')) :
    d = d' := by rw [h] at h'; cases h'; rfl

theorem absT_made {st : Interning} {a : Tm .int} (ha : a.Valid st.tab) :
    Made st (absT a st) fun X r => r.Valid X ∧ ∀ M (n : Nat), (X.den M a.id = .int n ∨ X.den M a.id = .int (-(n : Int))) →
      X.den M r.id = .int n := by
  unfold absT
  refine Made.bind' (B.int_made 0) fun z st1 h1 hz => ?_
  refine Made.bind' (B.lt_made (ha.le h1) (hz _ (Le.refl _)).1) fun l st2 h2 hl => ?_
  refine Made.bind' (B.sub_made (hz _ h2).1 ((ha.le h1).le h2)) fun d st3 h3 hd => ?_
  refine (B.ite_made (hl _ h3).1 (hd _ (Le.refl _)).1 ((ha.le h1).le (h2.trans h3))).mono fun X r hX h => ⟨h.1, ?_⟩
  have e := (Made.le (B.ite_made (hl _ h3).1 (hd _ (Le.refl _)).1 ((ha.le h1).le (h2.trans h3)))).trans hX
  intro M n hn
  rw [h.2 M, (hl X (h3.trans e)).2 M, (hd X e).2 M, (hz X (h2.trans (h3.trans e))).2 M]
  (rcases hn with hn | hn <;> simp only [hn, Val.toInt, Val.toBool] <;> split <;> simp_all); omega

theorem tdivT_made {st : Interning} {a b : Tm .int} (ha : a.Valid st.tab) (hb : b.Valid st.tab) :
    Made st (tdivT a b st) fun X r => r.Valid X ∧ ∀ M (x y : Int), X.den M a.id = .int x → X.den M b.id = .int y →
      X.den M r.id = .int (Gleam.div x y) := by
  unfold tdivT
  refine Made.bind' (B.int_made 0) fun z st1 h1 hz => ?_
  refine Made.bind' (absT_made (ha.le h1)) fun ax st2 h2 hax => ?_
  refine Made.bind' (absT_made ((hb.le h1).le h2)) fun ay st3 h3 hay => ?_
  refine Made.bind' (B.div_made (hax _ h3).1 (hay _ (Le.refl _)).1) fun q st4 h4 hq => ?_
  have e14 := h2.trans (h3.trans h4)
  refine Made.bind' (B.eq_made ((hb.le h1).le e14) (hz _ e14).1) fun e1 st5 h5 he1 => ?_
  have e15 := e14.trans h5
  refine Made.bind' (B.lt_made ((ha.le h1).le e15) (hz _ e15).1) fun l1 st6 h6 hl1 => ?_
  refine Made.bind' (B.lt_made ((hb.le h1).le (e15.trans h6)) (hz _ (e15.trans h6)).1) fun l2 st7 h7 hl2 => ?_
  refine Made.bind' (B.eq_made (hl1 _ h7).1 (hl2 _ (Le.refl _)).1) fun e2 st8 h8 he2 => ?_
  have e18 := e15.trans (h6.trans (h7.trans h8))
  refine Made.bind' (B.sub_made (hz _ e18).1 (hq _ (h5.trans (h6.trans (h7.trans h8)))).1) fun s1 st9 h9 hs1 => ?_
  refine Made.bind' (B.ite_made (he2 _ h9).1 (hq _ (h5.trans (h6.trans (h7.trans (h8.trans h9))))).1
    (hs1 _ (Le.refl _)).1) fun i1 st10 h10 hi1 => ?_
  have e110 := e18.trans (h9.trans h10)
  refine (B.ite_made (he1 _ (h6.trans (h7.trans (h8.trans (h9.trans h10))))).1 (hz _ e110).1
    (hi1 _ (Le.refl _)).1).mono fun X r hX h => ⟨h.1, ?_⟩
  have e := (Made.le (B.ite_made (he1 _ (h6.trans (h7.trans (h8.trans (h9.trans h10))))).1 (hz _ e110).1
    (hi1 _ (Le.refl _)).1)).trans hX
  intro M x y hx hy
  obtain ⟨m, hm⟩ := Int.eq_nat_or_neg x
  obtain ⟨n, hn⟩ := Int.eq_nat_or_neg y
  have X10 := h10.trans e
  have X9 := h9.trans X10
  have X8 := h8.trans X9
  have X7 := h7.trans X8
  have X6 := h6.trans X7
  have X5 := h5.trans X6
  have X4 := h4.trans X5
  have X3 := h3.trans X4
  have X2 := h2.trans X3
  have hax' := (hax X X3).2 M m (by rcases hm with rfl | rfl <;> simp [hx])
  have hay' := (hay X X4).2 M n (by rcases hn with rfl | rfl <;> simp [hy])
  rw [h.2 M, (he1 X X6).2 M, (hi1 X e).2 M, (he2 X X9).2 M, (hl1 X X7).2 M, (hl2 X X8).2 M, (hs1 X X10).2 M,
    (hq X X5).2 M, hax', hay', (hz X X2).2 M, hx, hy]
  simp only [Val.toInt, Val.toBool, Gleam.div]
  by_cases hy0 : y = 0
  · subst hy0; simp [BEq.beq, Val.beq]
  · have hn0 : (n : Int) ≠ 0 := by rcases hn with rfl | rfl <;> omega
    simp only [BEq.beq, Val.beq, hy0, decide_false, Bool.false_eq_true, ite_false, hn0]
    rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;>
      simp [Int.neg_tdiv, Int.tdiv_neg] <;>
      rcases Nat.eq_zero_or_pos m with rfl | hm <;> simp_all [Int.not_lt.mpr (Int.natCast_nonneg _)]

theorem tmodT_made {st : Interning} {a b : Tm .int} (ha : a.Valid st.tab) (hb : b.Valid st.tab) :
    Made st (tmodT a b st) fun X r => r.Valid X ∧ ∀ M (x y : Int), X.den M a.id = .int x → X.den M b.id = .int y →
      X.den M r.id = .int (Gleam.mod x y) := by
  unfold tmodT
  refine Made.bind' (B.int_made 0) fun z st1 h1 hz => ?_
  refine Made.bind' (absT_made (ha.le h1)) fun ax st2 h2 hax => ?_
  refine Made.bind' (absT_made ((hb.le h1).le h2)) fun ay st3 h3 hay => ?_
  refine Made.bind' (B.mod_made (hax _ h3).1 (hay _ (Le.refl _)).1) fun q st4 h4 hq => ?_
  have e14 := h2.trans (h3.trans h4)
  refine Made.bind' (B.eq_made ((hb.le h1).le e14) (hz _ e14).1) fun e1 st5 h5 he1 => ?_
  have e15 := e14.trans h5
  refine Made.bind' (B.lt_made ((ha.le h1).le e15) (hz _ e15).1) fun l1 st6 h6 hl1 => ?_
  have e16 := e15.trans h6
  refine Made.bind' (B.sub_made (hz _ e16).1 (hq _ (h5.trans h6)).1) fun s1 st7 h7 hs1 => ?_
  refine Made.bind' (B.ite_made (hl1 _ h7).1 (hs1 _ (Le.refl _)).1 (hq _ (h5.trans (h6.trans h7))).1)
    fun i1 st8 h8 hi1 => ?_
  have e18 := e16.trans (h7.trans h8)
  refine (B.ite_made (he1 _ (h6.trans (h7.trans h8))).1 (hz _ e18).1 (hi1 _ (Le.refl _)).1).mono
    fun X r hX h => ⟨h.1, ?_⟩
  have e := (Made.le (B.ite_made (he1 _ (h6.trans (h7.trans h8))).1 (hz _ e18).1 (hi1 _ (Le.refl _)).1)).trans hX
  intro M x y hx hy
  obtain ⟨m, hm⟩ := Int.eq_nat_or_neg x
  obtain ⟨n, hn⟩ := Int.eq_nat_or_neg y
  have X8 := h8.trans e
  have X7 := h7.trans X8
  have X6 := h6.trans X7
  have X5 := h5.trans X6
  have X4 := h4.trans X5
  have X3 := h3.trans X4
  have X2 := h2.trans X3
  have hax' := (hax X X3).2 M m (by rcases hm with rfl | rfl <;> simp [hx])
  have hay' := (hay X X4).2 M n (by rcases hn with rfl | rfl <;> simp [hy])
  rw [h.2 M, (he1 X X6).2 M, (hi1 X e).2 M, (hl1 X X7).2 M, (hs1 X X8).2 M, (hq X X5).2 M, hax', hay',
    (hz X X2).2 M, hx, hy]
  simp only [Val.toInt, Val.toBool, Gleam.mod]
  by_cases hy0 : y = 0
  · subst hy0; simp [BEq.beq, Val.beq]
  · have hn0 : (n : Int) ≠ 0 := by rcases hn with rfl | rfl <;> omega
    simp only [BEq.beq, Val.beq, hy0, decide_false, Bool.false_eq_true, ite_false, hn0]
    rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;>
      simp [Int.neg_tmod, Int.tmod_neg, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)] <;>
      rcases Nat.eq_zero_or_pos m with rfl | hm <;> simp_all [Int.not_lt.mpr (Int.natCast_nonneg _)]

theorem tupleD_ok {ts : List Ty} {d : Nat} (h : tupleD L T ts = .ok d) : ∃ n, L.find? (.tuple ts) = some (d, n) := by
  unfold tupleD at h
  split at h
  · cases h; exact ⟨_, by assumption⟩
  · cases h

end

section
variable {M : SolverModel} {L : Layout}

def EBag (L : Layout) (t : Ty) : t.den T → List Val → Prop := fun y vs => ∃ z, vs = [z] ∧ RelV L t y z
def ETab (L : Layout) (k w : Ty) : k.den T × w.den T → List Val → Prop :=
  fun e vs => ∃ zk zv, vs = [zk, zv] ∧ RelV L k e.1 zk ∧ RelV L w e.2 zv

theorem need_ok {α : Type} {r : EncodeGap} {o : Option α} {a : α} : need r o = .ok a ↔ o = some a := by
  cases o <;> simp [need]

theorem collD_coll {c : Ty} {item : List Ty} {d n dt : Nat} (h : collD L T c item = .ok (d, n, dt)) :
    L.coll? c item = some (d, n, dt) := need_ok.1 h

theorem collD_ok {c : Ty} {item : List Ty} {d n dt : Nat} (h : collD L T c item = .ok (d, n, dt)) :
    L.find? c = some (d, n) ∧ ∃ m, L.find? (.tuple (Ty.bool :: item)) = some (dt, m) :=
  Layout.coll?_eq.1 (collD_coll h)

theorem collD_dtOf {c : Ty} {item : List Ty} {d n dt : Nat} (h : collD L T c item = .ok (d, n, dt)) : L.dtOf c = d :=
  Layout.dtOf_eq (collD_ok h).1

theorem collD_count {c : Ty} {item : List Ty} {d n dt : Nat} (h : collD L T c item = .ok (d, n, dt)) : L.count c = n := by
  obtain ⟨hf, -⟩ := collD_ok h
  simp [Layout.count, hf]

/-- A related bag's value: its slots, holding a permutation of its items. -/
theorem bag_view {X : TermTable} {t : Ty} {xs : (Ty.bag t).den T} {b : Tm (L.sort (.bag t))}
    (hb : Rel M L X (.bag t) xs b) {d n dt : Nat} (hc : collD L T (.bag t) [t] = .ok (d, n, dt)) :
    ∃ sv ys, X.den M b.id = slotsVal (L.dtOf (.bag t)) dt sv ∧ sv.length = n ∧ (∀ p ∈ sv, p.2.length = 1) ∧
      ys.Perm xs ∧ Holds2 (EBag L t) ys sv := by
  obtain ⟨d', n', dt', sv, hc', hl, hv, hw, ys, hp, hh⟩ := (RelWith_bag L).1 hb.2
  rw [collD_coll hc] at hc'; cases hc'
  obtain rfl := collD_dtOf hc
  exact ⟨sv, ys, hv, hl, hw, hp, hh⟩

theorem bag_mk {X : TermTable} {t : Ty} {xs : (Ty.bag t).den T} {d n dt : Nat}
    (hc : collD L T (.bag t) [t] = .ok (d, n, dt)) {r : Tm (L.sort (.bag t))} (hr : r.Valid X)
    {sv : List (Bool × List Val)} (hS : X.den M r.id = slotsVal (L.dtOf (.bag t)) dt sv) (hl : sv.length = n)
    (hw : ∀ p ∈ sv, p.2.length = 1) {ys : List (t.den T)} (hp : ys.Perm xs) (hh : Holds2 (EBag L t) ys sv) :
    Rel M L X (.bag t) xs r :=
  ⟨hr, (RelWith_bag L).2 ⟨d, n, dt, sv, collD_coll hc, hl, collD_dtOf hc ▸ hS, hw, ys, hp, hh⟩⟩

theorem table_view {X : TermTable} {k w : Ty} {x : (Ty.table k w).den T} {b : Tm (L.sort (.table k w))}
    (hb : Rel M L X (.table k w) x b) {d n dt : Nat} (hc : collD L T (.table k w) [k, w] = .ok (d, n, dt)) :
    ∃ sv ys, X.den M b.id = slotsVal (L.dtOf (.table k w)) dt sv ∧ sv.length = n ∧ (∀ p ∈ sv, p.2.length = 2) ∧
      ys.Perm x.1 ∧ Holds2 (ETab L k w) ys sv := by
  obtain ⟨d', n', dt', sv, hc', hl, hv, hw, ys, hp, hh⟩ := (RelWith_table L).1 hb.2
  rw [collD_coll hc] at hc'; cases hc'
  obtain rfl := collD_dtOf hc
  exact ⟨sv, ys, hv, hl, hw, hp, hh⟩

theorem table_mk {X : TermTable} {k w : Ty} {x : (Ty.table k w).den T} {d n dt : Nat}
    (hc : collD L T (.table k w) [k, w] = .ok (d, n, dt)) {r : Tm (L.sort (.table k w))} (hr : r.Valid X)
    {sv : List (Bool × List Val)} (hS : X.den M r.id = slotsVal (L.dtOf (.table k w)) dt sv) (hl : sv.length = n)
    (hw : ∀ p ∈ sv, p.2.length = 2) {ys : List (k.den T × w.den T)} (hp : ys.Perm x.1)
    (hh : Holds2 (ETab L k w) ys sv) : Rel M L X (.table k w) x r :=
  ⟨hr, (RelWith_table L).2 ⟨d, n, dt, sv, collD_coll hc, hl, collD_dtOf hc ▸ hS, hw, ys, hp, hh⟩⟩

theorem foldl_add (acc : Int) (l : List Int) : l.foldl (· + ·) acc = acc + l.sum := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, ih, List.sum_cons]; omega

theorem sum_perm {l l' : List Int} (h : l.Perm l') : l.sum = l'.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Each slot's items run through a related closure: built terms, and where the items are related and the condition
holds, a related result. -/
theorem slotTerms_made {ps : List Ty} {r : Ty} {ss : List SmtSort} {xf : (Ty.fn ps r).den T} {sf : Code L (.fn ps r)}
    {X0 : TermTable} (hf : Rel M L X0 (.fn ps r) xf sf) {hss : ps.map L.sort = ss} {st : Interning}
    (h0 : X0.Le st.tab) {S : List (Slot ss)} (hS : SlotsValid st.tab S) :
    MadeOk st ((slotTerms sf S hss).run st) fun X R => Forall2 (fun sl rc => rc.1.Valid X ∧ rc.2.Valid X ∧
      ∀ y, RelVs L ps y (sl.2.dens X M) → X.Holds M rc.2 → RelV L r (xf y) (X.den M rc.1.id)) S R := by
  unfold slotTerms
  refine MadeOk.mapM S fun sl hsl st' h' => ?_
  have hv : (sl.2.cast hss.symm).Valid st'.tab := SlotItems.Valid.cast _ ((hS sl hsl).2.le h')
  simp only [slotApply]
  refine MadeOk.bind (P := fun X vc => vc.2.Valid X ∧ Code.Valid X r vc.1 ∧ ∀ y, RelVs L ps y (sl.2.dens X M) →
      X.Holds M vc.2 → Rel M L X r (xf y) vc.1)
    (MadeOk.bind (MadeOk.ofExcept (P := fun _ cs => Codes.ofItems? ps (sl.2.cast hss.symm) = some cs)
    fun cs h _ _ => need_ok.1 h) fun cs st1 h1 hcs => ?_) fun vc st2 h2 hvc => ?_
  · have hcs' := hcs _ (TermTable.Le.refl _)
    have hr := hf st1 cs (h0.trans (h'.trans h1)) (codes_valid_ofItems hcs' (hv.le h1))
    refine hr.mono fun X vc hX h => ⟨h.1, h.2.1, fun y hy hc => h.2.2 y ?_ hc⟩
    refine rels_ofItems hcs' y (hv.le h1) ?_
    rw [SlotItems.dens_cast, ← SlotItems.dens_le (hr.1.trans hX) M ((hS sl hsl).2.le (h'.trans h1))]
    exact hy
  obtain ⟨v, c⟩ := vc
  dsimp only
  refine MadeOk.bind (MadeOk.ofExcept (P := fun _ t => Code.sorted? r v = some t) fun t h _ _ => need_ok.1 h)
    fun t st3 h3 ht => MadeOk.pure fun X hX => ?_
  obtain ⟨hc, hvv, hrel⟩ := hvc X (h3.trans hX)
  have ht' := ht _ (TermTable.Le.refl _)
  exact ⟨hvv.sorted ht', hc, fun y hy hh => ((rel_sorted? ht' (xf y)).1 (hrel y hy hh)).2⟩

theorem slotTerms_valid {ps : List Ty} {r : Ty} {ss : List SmtSort} {sf : Code L (.fn ps r)} {X0 : TermTable}
    (hf : Code.Valid X0 (.fn ps r) sf) {hss : ps.map L.sort = ss} {st : Interning} (h0 : X0.Le st.tab)
    {S : List (Slot ss)} (hS : SlotsValid st.tab S) :
    MadeOk st ((slotTerms sf S hss).run st) fun X R => Forall2 (fun _ rc => rc.1.Valid X ∧ rc.2.Valid X) S R := by
  unfold slotTerms
  refine MadeOk.mapM S fun sl hsl st' h' => ?_
  have hv : (sl.2.cast hss.symm).Valid st'.tab := SlotItems.Valid.cast _ ((hS sl hsl).2.le h')
  simp only [slotApply]
  refine MadeOk.bind (P := fun X vc => vc.2.Valid X ∧ Code.Valid X r vc.1)
    (MadeOk.bind (MadeOk.ofExcept (P := fun _ cs => Codes.ofItems? ps (sl.2.cast hss.symm) = some cs)
    fun cs h _ _ => need_ok.1 h) fun cs st1 h1 hcs => ?_) fun vc st2 h2 hvc => ?_
  · exact hf st1 cs (h0.trans (h'.trans h1)) (codes_valid_ofItems (hcs _ (TermTable.Le.refl _)) (hv.le h1))
  obtain ⟨v, c⟩ := vc
  dsimp only
  refine MadeOk.bind (MadeOk.ofExcept (P := fun _ t => Code.sorted? r v = some t) fun t h _ _ => need_ok.1 h)
    fun t st3 h3 ht => MadeOk.pure fun X hX => ?_
  obtain ⟨hc, hvv⟩ := hvc X (h3.trans hX)
  exact ⟨hvv.sorted (ht _ (TermTable.Le.refl _)), hc⟩

/-- Each slot's items run through a closure built in `X0`: built terms, and for each closure value related to it, the
meaning `slotTerms_made` gives. -/
theorem slotTerms_ok {ps : List Ty} {r : Ty} {ss : List SmtSort} {sf : Code L (.fn ps r)} {X0 : TermTable}
    (hf : Code.Valid X0 (.fn ps r) sf) {hss : ps.map L.sort = ss} {st : Interning} (h0 : X0.Le st.tab)
    {S : List (Slot ss)} (hS : SlotsValid st.tab S) :
    MadeOk st ((slotTerms sf S hss).run st) fun X R => Forall2 (fun _ rc => rc.1.Valid X ∧ rc.2.Valid X) S R ∧
      ∀ xf : (Ty.fn ps r).den T, Rel M L X0 (.fn ps r) xf sf → Forall2 (fun sl rc => rc.1.Valid X ∧ rc.2.Valid X ∧
        ∀ y, RelVs L ps y (sl.2.dens X M) → X.Holds M rc.2 → RelV L r (xf y) (X.den M rc.1.id)) S R :=
  MadeOk.forall_imp (slotTerms_valid hf h0 hS) fun _ hx => slotTerms_made hx h0 hS

theorem relV_bool (x : Ty.bool.den T) (v : Val) : RelV L Ty.bool x v ↔ v = .bool (Ty.toBool x) := RelWith_bool L

/-- Each slot's items run through a closure exact at `X0`: where the items are related, the condition holds exactly when
the closure's fitting holds. -/
theorem slotTerms_exact {ps : List Ty} {r : Ty} {ss : List SmtSort} {xf : (Ty.fn ps r).den T} {φ : Fitting T (.fn ps r)}
    {sf : Code L (.fn ps r)} {X0 : TermTable} (hf : FRel M L X0 (.fn ps r) xf φ sf) {hss : ps.map L.sort = ss}
    {st : Interning} (h0 : X0.Le st.tab) {S : List (Slot ss)} (hS : SlotsValid st.tab S) :
    MadeOk st ((slotTerms sf S hss).run st) fun X R => Forall2 (fun sl rc =>
      ∀ y φs, RelVs L ps y (sl.2.dens X M) → (X.Holds M rc.2 ↔ (φ y φs).1)) S R := by
  unfold slotTerms
  refine MadeOk.mapM S fun sl hsl st' h' => ?_
  have hv : (sl.2.cast hss.symm).Valid st'.tab := SlotItems.Valid.cast _ ((hS sl hsl).2.le h')
  simp only [slotApply]
  refine MadeOk.bind (P := fun X vc => ∀ y φs, RelVs L ps y (sl.2.dens X M) → (X.Holds M vc.2 ↔ (φ y φs).1))
    (MadeOk.bind (MadeOk.ofExcept (P := fun _ cs => Codes.ofItems? ps (sl.2.cast hss.symm) = some cs)
    fun cs h _ _ => need_ok.1 h) fun cs st1 h1 hcs => ?_) fun vc st2 h2 hvc => ?_
  · have hcs' := hcs _ (TermTable.Le.refl _)
    have hr := hf st1 cs (h0.trans (h'.trans h1)) (codes_valid_ofItems hcs' (hv.le h1))
    refine hr.mono fun X vc hX h y φs hy => (h y φs ?_ (frels_of_notFn (ofItems_notFn hcs') _ _ _)).1
    refine rels_ofItems hcs' y (hv.le h1) ?_
    rw [SlotItems.dens_cast, ← SlotItems.dens_le (hr.1.trans hX) M ((hS sl hsl).2.le (h'.trans h1))]
    exact hy
  obtain ⟨v, c⟩ := vc
  dsimp only
  exact MadeOk.bind (MadeOk.ofExcept (P := fun _ t => Code.sorted? r v = some t) fun t h _ _ => need_ok.1 h)
    fun t st3 h3 _ => MadeOk.pure fun X hX => hvc X (h3.trans hX)

/-- `slotTerms_ok` with, for each closure value and fitting exact at `X0`, the exactness `slotTerms_exact` gives. -/
theorem slotTerms_fits {ps : List Ty} {r : Ty} {ss : List SmtSort} {sf : Code L (.fn ps r)} {X0 : TermTable}
    (hf : Code.Valid X0 (.fn ps r) sf) {hss : ps.map L.sort = ss} {st : Interning} (h0 : X0.Le st.tab)
    {S : List (Slot ss)} (hS : SlotsValid st.tab S) :
    MadeOk st ((slotTerms sf S hss).run st) fun X R => (Forall2 (fun _ rc => rc.1.Valid X ∧ rc.2.Valid X) S R ∧
      ∀ xf : (Ty.fn ps r).den T, Rel M L X0 (.fn ps r) xf sf → Forall2 (fun sl rc => rc.1.Valid X ∧ rc.2.Valid X ∧
        ∀ y, RelVs L ps y (sl.2.dens X M) → X.Holds M rc.2 → RelV L r (xf y) (X.den M rc.1.id)) S R) ∧
      ∀ xφ : (Ty.fn ps r).den T × Fitting T (.fn ps r), FRel M L X0 (.fn ps r) xφ.1 xφ.2 sf →
        Forall2 (fun sl rc => ∀ y φs, RelVs L ps y (sl.2.dens X M) → (X.Holds M rc.2 ↔ (xφ.2 y φs).1)) S R :=
  MadeOk.forall_imp (slotTerms_ok hf h0 hS) fun _ hx => slotTerms_exact hx h0 hS

theorem allFit_perm {α : Type} {P : α → Prop} {ys xs : List α} (hp : ys.Perm xs) :
    (∀ y ∈ ys, P y) ↔ allFit xs P :=
  ⟨fun h x hx => h x (hp.mem_iff.2 hx), fun h y hy => h y (hp.mem_iff.1 hy)⟩

/-- Every occupied slot's guard holds exactly when every item satisfies `P`, given each guard's exactness on its
occupied slot's items. -/
theorem guards_exact {α : Type} {E : α → List Val → Prop} {P : α → Prop} {ss : List SmtSort} {s : SmtSort}
    {X : TermTable} (G : Slot ss → Tm s × Tm .bool → Prop)
    (hG : ∀ sl r y, G sl r → X.den M sl.1.id = .bool true → E y (sl.2.dens X M) → (X.Holds M r.2 ↔ P y)) :
    {S : List (Slot ss)} → {sv : List (Bool × List Val)} → {ys : List α} → {R : List (Tm s × Tm .bool)} →
    SlotsDen X M S sv → Holds2 E ys sv → Forall2 G S R → (GuardsHold X M S (R.map (·.2)) ↔ ∀ y ∈ ys, P y)
  | [], [], [], [], _, _, _ => by simp [GuardsHold]
  | [], [], _ :: _, [], _, h, _ => nomatch h
  | (f, xs) :: S, (false, vs) :: sv, ys, r :: R, ⟨hf, hx, h⟩, he, ⟨_, hR⟩ => by
    have ih := guards_exact G hG h (by simpa [Holds2, occupied] using he) hR
    rw [← ih]
    simp [GuardsHold, hf, Val.toBool]
  | (f, xs) :: S, (true, vs) :: sv, y :: ys, r :: R, ⟨hf, hx, h⟩, he, ⟨hr, hR⟩ => by
    simp only [Holds2, occupied, ite_true, List.filterMap_cons, Forall2] at he
    have ih := guards_exact G hG h he.2 hR
    have hy := hG _ r y hr hf (by rw [hx]; exact he.1)
    simp only [List.mem_cons, forall_eq_or_imp]
    rw [← ih, ← hy]
    simp [GuardsHold, TermTable.Holds, hf, Val.toBool]
  | (_, _) :: _, (true, _) :: _, [], _, _, he, _ => by simp [Holds2, occupied, Forall2] at he

theorem guards_forall2 {ss : List SmtSort} {T : TermTable} {M : SolverModel} : {S : List (Slot ss)} → {cs : List (Tm .bool)} →
    {os : List (Tm .bool)} →
    Forall2 (fun p o => T.Holds M o ↔ (T.Holds M p.1 → T.Holds M p.2))
      (List.zipWith (fun (f, _) c => (f, c)) S cs) os →
    ((∀ o ∈ os, T.Holds M o) ↔ GuardsHold T M S cs)
  | [], _, [], _ => by simp [GuardsHold]
  | _ :: _, [], [], _ => by simp [GuardsHold]
  | (f, xs) :: S, c :: cs, o :: os, ⟨h, hs⟩ => by
    have ih := guards_forall2 hs
    have h' : T.Holds M o ↔ (T.Holds M f → T.Holds M c) := h
    show (∀ o' ∈ o :: os, T.Holds M o') ↔
      (((T.den M f.id).toBool = true → (T.den M c.id).toBool = true) ∧ GuardsHold T M S cs)
    rw [List.forall_mem_cons, ← ih, h']
    exact Iff.rfl

/-- Each occupied slot's guard holds: what `guardsT` means. -/
theorem guardsT_made {ss : List SmtSort} {st : Interning} {S : List (Slot ss)} {cs : List (Tm .bool)} (hS : SlotsValid st.tab S)
    (hc : QsValid st.tab cs) :
    Made st (guardsT S cs st) fun T r => r.Valid T ∧ ∀ M, (T.Holds M r ↔ GuardsHold T M S cs) := by
  simp only [guardsT]
  refine Made.bind' (Made.mapM (R := fun p T o => o.Valid T ∧ ∀ M, (T.Holds M o ↔ (T.Holds M p.1 → T.Holds M p.2)))
    (List.zipWith (fun (f, _) c => (f, c)) S cs) fun p hp st' h' => ?_) fun os st1 h1 hos => ?_
  · obtain ⟨sl, hsl, c, hc', rfl⟩ := mem_zipWith_of hp
    obtain ⟨f, xs⟩ := sl
    have hf : f.Valid st'.tab := (hS _ hsl).1.le h'
    have hcv := (hc c hc').le h'
    refine Made.bind' (B.not_made hf) fun nf st2 h2 hnf => ?_
    have ho := B.or_made (hnf _ (TermTable.Le.refl _)).1 (hcv.le h2)
    refine ho.mono fun T r hT hr => ⟨hr.1, fun M => ?_⟩
    have e1 := (hnf T (ho.le.trans hT)).2 M
    show T.Holds M r ↔ (T.Holds M f → T.Holds M c)
    simp only [TermTable.Holds, hr.2 M, e1, toBool_bool]
    cases (T.den M f.id).toBool <;> cases (T.den M c.id).toBool <;> simp
  · have hos1 := hos _ (TermTable.Le.refl _)
    have ha := B.allT_made (st := st1) (as := os) fun o ho => by
      obtain ⟨_, _, hR⟩ := forall2_mem_right hos1 o ho
      exact hR.1
    refine ha.mono fun T r hT hr => ⟨hr.1, fun M => ?_⟩
    rw [hr.2 M]
    exact guards_forall2 (forall2_imp (fun p o h => (h.2 M)) (hos T (ha.le.trans hT)))

theorem slotGuards_exact {ps : List Ty} {r : Ty} {φ : Fitting T (.fn ps r)} {X : TermTable} {α : Type}
    {E : α → List Val → Prop} (toD : α → Ty.dens T ps) (toF : Fittings T ps)
    (hE : ∀ y vs, E y vs → RelVs L ps (toD y) vs) {ss : List SmtSort} {S : List (Slot ss)}
    {sv : List (Bool × List Val)} {ys : List α} {R : List (Tm (L.sort r) × Tm .bool)}
    (hR : Forall2 (fun sl rc => ∀ y φs, RelVs L ps y (sl.2.dens X M) → (X.Holds M rc.2 ↔ (φ y φs).1)) S R)
    (hS : SlotsDen X M S sv) (hy : Holds2 E ys sv) :
    GuardsHold X M S (R.map (·.2)) ↔ ∀ y ∈ ys, (φ (toD y) toF).1 :=
  guards_exact _ (fun _ _ y h _ he => h (toD y) toF (hE y _ he)) hS hy hR

theorem slotTerms_aligned {ps : List Ty} {r : Ty} {ss : List SmtSort} {xf : (Ty.fn ps r).den T} {X : TermTable}
    {α : Type} {E : α → List Val → Prop} (toD : α → Ty.dens T ps) (hE : ∀ y vs, E y vs → RelVs L ps (toD y) vs)
    {S : List (Slot ss)} {sv : List (Bool × List Val)} {ys : List α} {R : List (Tm (L.sort r) × Tm .bool)}
    (hR : Forall2 (fun sl rc => rc.1.Valid X ∧ rc.2.Valid X ∧
      ∀ y, RelVs L ps y (sl.2.dens X M) → X.Holds M rc.2 → RelV L r (xf y) (X.den M rc.1.id)) S R)
    (hS : SlotsDen X M S sv) (hy : Holds2 E ys sv) (hg : GuardsHold X M S (R.map (·.2))) :
    AlignedV X M E (fun y v => RelV L r (xf (toD y)) v) S (R.map (·.1)) sv ys :=
  aligned_of _ (fun _ _ y h _ he hc => h.2.2 (toD y) (hE y _ he) hc) hS hy hR hg

theorem slotPreds_aligned {ps : List Ty} {ss : List SmtSort} {xf : (Ty.fn ps Ty.bool).den T} {X : TermTable}
    {α : Type} {E : α → List Val → Prop} (toD : α → Ty.dens T ps) (hE : ∀ y vs, E y vs → RelVs L ps (toD y) vs)
    {S : List (Slot ss)} {sv : List (Bool × List Val)} {ys : List α} {R : List (Tm (L.sort .bool) × Tm .bool)}
    (hR : Forall2 (fun sl rc => rc.1.Valid X ∧ rc.2.Valid X ∧
      ∀ y, RelVs L ps y (sl.2.dens X M) → X.Holds M rc.2 → RelV L .bool (xf y) (X.den M rc.1.id)) S R)
    (hS : SlotsDen X M S sv) (hy : Holds2 E ys sv) (hg : GuardsHold X M S (R.map (·.2))) :
    Aligned X M E (fun y => Ty.toBool (xf (toD y))) S (R.map (·.1)) sv ys :=
  alignedV_mono (fun _ v h => (relV_bool _ v).1 h) (slotTerms_aligned toD hE hR hS hy hg)

theorem occupied_lt_iff : (sv : List (Bool × List Val)) → ((occupied sv).length < sv.length ↔ sv.all (·.1) = false)
  | [] => by simp [occupied]
  | (b, vs) :: sv => by
    have ih := occupied_lt_iff sv
    have := occupied_length_le sv
    cases b <;> (simp [occupied] at ih this ⊢; try omega)

/-- An occupied insertion finds a free slot exactly when one is free. -/
theorem insert_exact (xv : List Val) (sv : List (Bool × List Val)) :
    (insertVals xv true sv).2 = false ↔ (occupied sv).length < sv.length := by
  rw [occupied_lt_iff, (insertVals_occupied xv true sv).2]; simp

/-- An occupied insertion that found a free slot: the new slot values keep the widths and hold the item too. -/
theorem insertVals_rel {α : Type} {E : α → List Val → Prop} {w : Nat} {sv : List (Bool × List Val)} {ys : List α}
    (hw : ∀ p ∈ sv, p.2.length = w) (hy : Holds2 E ys sv) {xv : List Val} (hxl : xv.length = w) {y : α}
    (hey : E y xv) (hfit : (insertVals xv true sv).2 = false) :
    ∃ ys', (insertVals xv true sv).1.length = sv.length ∧ (∀ p ∈ (insertVals xv true sv).1, p.2.length = w) ∧
      ys'.Perm (y :: ys) ∧ Holds2 E ys' (insertVals xv true sv).1 := by
  obtain ⟨hocc, -⟩ := insertVals_occupied xv true sv
  obtain ⟨hl, hw'⟩ := insertVals_length xv w hxl true sv hw
  rw [hfit] at hocc
  simp only [and_self, ite_true, List.singleton_append] at hocc
  obtain ⟨ys', hperm, hh⟩ := forall2_perm hocc.symm (as := y :: ys) ⟨hey, hy⟩
  exact ⟨ys', hl, hw', hperm, hh⟩

theorem moveAll_made {α : Type} (E : α → List Val → Prop) (d dt : Nat) {ss : List SmtSort} :
    {st : Interning} → {S : List (Slot ss)} → SlotsValid st.tab S → {U : List (Slot ss)} → SlotsValid st.tab U →
    Made st (moveAll d dt U S st) fun X r => SlotsValid X r.1 ∧ r.2.Valid X ∧ (∀ M sv ys tv zs,
      SlotsDen X M S sv → (∀ p ∈ sv, p.2.length = ss.length) → Holds2 E ys sv →
      SlotsDen X M U tv → (∀ p ∈ tv, p.2.length = ss.length) → Holds2 E zs tv → X.Holds M r.2 →
      ∃ tv' zs', SlotsDen X M r.1 tv' ∧ tv'.length = tv.length ∧ (∀ p ∈ tv', p.2.length = ss.length) ∧
        zs'.Perm (ys ++ zs) ∧ Holds2 E zs' tv') ∧ ∀ M sv tv,
      SlotsDen X M S sv → (∀ p ∈ sv, p.2.length = ss.length) → SlotsDen X M U tv → (∀ p ∈ tv, p.2.length = ss.length) →
      (X.Holds M r.2 ↔ (occupied sv).length + (occupied tv).length ≤ tv.length)
  | st, [], _, U, hU => by
    simp only [moveAll]
    refine Made.bind' (B.lit_made true) fun c st1 h1 hc => Made.pure' fun X hX =>
      ⟨hU.le (h1.trans hX), (hc X hX).1, fun M sv ys tv zs hS _ hy hT htw hz _ => ?_, fun M sv tv hS _ _ _ => ?_⟩
    · match sv, hS with
      | [], _ =>
        have : ys = [] := by cases ys <;> simp_all [Holds2, occupied, Forall2]
        subst this
        exact ⟨tv, zs, hT, rfl, htw, List.Perm.refl _, hz⟩
    · match sv, hS with
      | [], _ =>
        simp only [TermTable.Holds, (hc X hX).2 M, occupied, List.filterMap_nil, List.length_nil, Nat.zero_add]
        exact ⟨fun _ => occupied_length_le tv, fun _ => rfl⟩
  | st, (f, xs) :: S, hS, U, hU => by
    have hS' := slotsValid_cons.1 hS
    simp only [moveAll]
    refine Made.bind' (insertSlots_made hS'.1.2 hS'.1.1 hU) fun r1 st1 h1 hr1 => ?_
    obtain ⟨U', p⟩ := r1
    dsimp only
    have hr1' := hr1 _ (TermTable.Le.refl _)
    refine Made.bind' (slotsTerm_made (d := d) (dt := dt) hr1'.1) fun t st2 h2 ht => ?_
    refine Made.bind' (slotsOf_made (n := U'.length) (ss := ss) (ht _ (TermTable.Le.refl _)).1) fun U2 st3 h3 hU2 => ?_
    have l13 := h1.trans (h2.trans h3)
    refine Made.bind' (moveAll_made E d dt (hS'.2.le l13) (hU2 _ (TermTable.Le.refl _)).1) fun r2 st4 h4 hr2 => ?_
    obtain ⟨U'', c⟩ := r2
    dsimp only
    refine Made.bind' (B.not_made (hr1'.2.1.le (h2.trans (h3.trans h4)))) fun np st5 h5 hnp => ?_
    refine Made.bind' (B.and_made (hnp _ (TermTable.Le.refl _)).1 ((hr2 _ h5).2.1)) fun o st6 h6 ho => Made.pure' fun X hX => ?_
    have X6 := h6.trans hX
    have X5 := h5.trans X6
    have X4 := h4.trans X5
    have X3 := h3.trans X4
    have X2 := h2.trans X3
    refine ⟨(hr2 X X5).1, (ho X hX).1, fun M sv ys tv zs hSd hw hy hT htw hz hc => ?_, fun M sv tv hSd hw hT htw => ?_⟩
    rotate_left
    · match sv, hSd with
      | (b, vs) :: sv, ⟨hf, hx, hSd⟩ =>
      have hvs : vs.length = ss.length := hw (b, vs) (by simp)
      have hw' : ∀ p ∈ sv, p.2.length = ss.length := fun q hq => hw q (by simp [hq])
      obtain ⟨e1, e2⟩ := (hr1 X X2).2.2.2 M tv b hf hT
      rw [hx] at e1 e2
      obtain ⟨hl1, hw1⟩ := insertVals_length vs ss.length hvs b tv htw
      have hlen : (insertVals vs b tv).1.length = U'.length := by
        rw [hl1, ← slotsDen_length hT, (hr1 X X2).2.2.1]
      have hT1 : SlotsDen X M U2 (insertVals vs b tv).1 :=
        (hU2 X X4).2.2 M _ (by rw [(ht X X3).2 M _ e1]) hlen hw1
      have ih := (hr2 X X5).2.2.2 M sv _ hSd hw' hT1 hw1
      have hiff : X.Holds M o ↔ (insertVals vs b tv).2 = false ∧ X.Holds M c := by
        simp only [TermTable.Holds, (ho X hX).2 M, (hnp X X6).2 M, e2, Val.toBool, Bool.and_eq_true,
          Bool.not_eq_true']
      rw [hiff, ih, hl1]
      obtain ⟨hocc, hp⟩ := insertVals_occupied vs b tv
      have hle := occupied_length_le tv
      cases b with
      | false =>
        simp only [insertVals_false] at hocc ⊢
        simp [occupied]
      | true =>
        have hnot : (insertVals vs true tv).2 = false ↔ (occupied tv).length < tv.length := by
          rw [occupied_lt_iff, hp]; simp
        have hc : (occupied ((true, vs) :: sv)).length = (occupied sv).length + 1 := by simp [occupied]
        rw [hnot, hc]
        have hfit : ∀ (hlt : (occupied tv).length < tv.length),
            (occupied (insertVals vs true tv).1).length = (occupied tv).length + 1 := by
          intro hlt
          have hp' : (insertVals vs true tv).2 = false := hnot.2 hlt
          rw [hp'] at hocc
          simp only [and_self, ite_true, List.singleton_append] at hocc
          rw [hocc.length_eq]; rfl
        constructor
        · rintro ⟨hlt, h⟩
          rw [hfit hlt] at h; omega
        · intro h
          have hlt : (occupied tv).length < tv.length := by omega
          exact ⟨hlt, by rw [hfit hlt]; omega⟩
    match sv, hSd with
    | (b, vs) :: sv, ⟨hf, hx, hSd⟩ =>
    have hvs : vs.length = ss.length := hw (b, vs) (by simp)
    have hw' : ∀ p ∈ sv, p.2.length = ss.length := fun q hq => hw q (by simp [hq])
    obtain ⟨e1, e2⟩ := (hr1 X X2).2.2.2 M tv b hf hT
    rw [hx] at e1 e2
    have hc' := hc
    rw [TermTable.Holds, (ho X hX).2 M, (hnp X X6).2 M, e2] at hc'
    simp only [Val.toBool, Bool.and_eq_true, Bool.not_eq_true'] at hc'
    obtain ⟨hp, hcc⟩ := hc'
    obtain ⟨hl1, hw1⟩ := insertVals_length vs ss.length hvs b tv htw
    have hlen : (insertVals vs b tv).1.length = U'.length := by
      rw [hl1, ← slotsDen_length hT, (hr1 X X2).2.2.1]
    have hT1 : SlotsDen X M U2 (insertVals vs b tv).1 :=
      (hU2 X X4).2.2 M _ (by rw [(ht X X3).2 M _ e1]) hlen hw1
    cases b with
    | false =>
      simp only [insertVals_false] at hT1 hw1 hl1
      obtain ⟨tv2, zs2, r1, r2, r3, r4, r5⟩ :=
        (hr2 X X5).2.2.1 M sv ys tv zs hSd hw' (by simpa [Holds2, occupied] using hy) hT1 hw1 hz hcc
      exact ⟨tv2, zs2, r1, r2, r3, r4, r5⟩
    | true =>
      obtain ⟨y, ys', rfl, hey, hy'⟩ : ∃ y ys', ys = y :: ys' ∧ E y vs ∧ Holds2 E ys' sv := by
        cases ys with
        | nil => simp [Holds2, occupied, Forall2] at hy
        | cons y ys' =>
          simp only [Holds2, occupied, ite_true, List.filterMap_cons, Forall2] at hy
          exact ⟨y, ys', rfl, hy⟩
      obtain ⟨zs1, -, -, hp1, hh1⟩ := insertVals_rel htw hz hvs hey hp
      obtain ⟨tv2, zs2, r1, r2, r3, r4, r5⟩ := (hr2 X X5).2.2.1 M sv ys' _ zs1 hSd hw' hy' hT1 hw1 hh1 hcc
      refine ⟨tv2, zs2, r1, r2.trans hl1, r3, r4.trans ?_, r5⟩
      exact (List.Perm.append_left ys' hp1).trans List.perm_middle

theorem resize_made {α : Type} (E : α → List Val → Prop) (d dt n : Nat) {ss : List SmtSort} {st : Interning}
    {dflt : SlotItems ss} (hd : dflt.Valid st.tab) {S : List (Slot ss)} (hS : SlotsValid st.tab S) :
    Made st (resizeSlots d dt dflt n S st) fun X r => SlotsValid X r.1 ∧ r.2.Valid X ∧ (∀ M sv ys,
      SlotsDen X M S sv → (∀ p ∈ sv, p.2.length = ss.length) → Holds2 E ys sv → X.Holds M r.2 →
      ∃ sv' ys', SlotsDen X M r.1 sv' ∧ sv'.length = n ∧ (∀ p ∈ sv', p.2.length = ss.length) ∧ ys'.Perm ys ∧
        Holds2 E ys' sv') ∧ ∀ M sv, SlotsDen X M S sv → (∀ p ∈ sv, p.2.length = ss.length) →
      (X.Holds M r.2 ↔ (occupied sv).length ≤ n) := by
  have hfree : ∀ (X : TermTable) M m, ∀ p ∈ List.replicate m (false, dflt.dens X M), p.2.length = ss.length := by
    intro X M m p hp
    simp only [List.mem_replicate] at hp
    rw [hp.2, SlotItems.length_dens]
  unfold resizeSlots
  refine Made.bind' (B.lit_made false) fun ff st1 h1 hff => ?_
  have hrep : ∀ X, st1.tab.Le X → SlotsValid X (List.replicate n (ff, dflt)) := fun X hX =>
    slotsValid_replicate (sl := (ff, dflt)) ⟨(hff X hX).1, hd.le (h1.trans hX)⟩ n
  by_cases hle : S.length ≤ n
  · simp only [hle, ↓reduceIte]
    refine Made.bind' (B.lit_made true) fun tr st2 h2 htr => Made.pure' fun X hX => ?_
    refine ⟨?_, (htr X hX).1, fun M sv ys hSd hw hy _ => ?_, fun M sv hSd _ => ?_⟩
    rotate_right
    · have := occupied_length_le sv
      rw [← slotsDen_length hSd] at this
      simp only [TermTable.Holds, (htr X hX).2 M]
      exact ⟨fun _ => by omega, fun _ => rfl⟩
    · exact slotsValid_append.2 ⟨hS.le (h1.trans (h2.trans hX)),
        slotsValid_replicate (sl := (ff, dflt)) ⟨(hff X (h2.trans hX)).1, hd.le (h1.trans (h2.trans hX))⟩ _⟩
    · refine ⟨sv ++ List.replicate (n - S.length) (false, dflt.dens X M), ys,
        slotsDen_append hSd (empty_den (fun M => (hff X (h2.trans hX)).2 M) dflt _), ?_, ?_, List.Perm.refl _, ?_⟩
      · rw [List.length_append, List.length_replicate, ← slotsDen_length hSd]; omega
      · intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact hw p hp
        · exact hfree X M _ p hp
      · simpa [Holds2, occupied_append, occupied_empty] using hy
  · simp only [hle, ↓reduceIte]
    refine (moveAll_made E d dt (hS.le h1) (hrep _ (TermTable.Le.refl _))).mono fun X r hX h =>
      ⟨h.1, h.2.1, fun M sv ys hSd hw hy hc => ?_, fun M sv hSd hw => ?_⟩
    all_goals have e := (Made.le (moveAll_made E d dt (hS.le h1) (hrep _ (TermTable.Le.refl _)))).trans hX
    rotate_right
    · rw [h.2.2.2 M sv _ hSd hw (empty_den (fun M => (hff X e).2 M) dflt n) (hfree X M n), occupied_empty]
      simp
    obtain ⟨tv, zs, r1, r2, r3, r4, r5⟩ := h.2.2.1 M sv ys _ [] hSd hw hy
      (empty_den (fun M => (hff X e).2 M) dflt n) (hfree X M n) (by simp [Holds2, occupied_empty, Forall2]) hc
    exact ⟨tv, zs, r1, by simpa using r2, r3, by simpa using r4, r5⟩

/-- `eq`, run from any table that keeps `X0` (the one it was built in) on terms valid there, builds the equality of
related values. -/
def EqOk (T : Ir.TypeTable) (M : SolverModel) (L : Layout) (X0 : TermTable) (t : Ty) (eq : EqT (L.sort t)) : Prop :=
  ∀ (st : Interning) (a b : Tm (L.sort t)), X0.Le st.tab → a.Valid st.tab → b.Valid st.tab → Made st (eq a b st) fun X r =>
    r.Valid X ∧ ∀ (x y : t.den T), RelV L t x (X.den M a.id) → RelV L t y (X.den M b.id) →
      X.den M r.id = .bool (Ty.deq T t x y)

theorem eBag_rels {t : Ty} (y : t.den T) (vs : List Val) (h : EBag L t y vs) : RelVs L [t] (y, ()) vs := by
  obtain ⟨z, rfl, hz⟩ := h; exact ⟨z, [], rfl, hz, rfl⟩

theorem eTab_rels {k w : Ty} (e : k.den T × w.den T) (vs : List Val) (h : ETab L k w e vs) :
    RelVs L [k, w] (e.1, e.2, ()) vs := by
  obtain ⟨zk, zv, rfl, hk, hv⟩ := h; exact ⟨zk, [zv], rfl, hk, zv, [], rfl, hv, rfl⟩

end

section
variable {M : SolverModel} {L : Layout}

mutual
theorem Val.beq_refl : (a : Val) → Val.beq a a = true
  | .int _ | .bool _ | .str _ => by simp [Val.beq]
  | .ctor _ _ as => by simp [Val.beq, Val.beqs_refl as]
theorem Val.beqs_refl : (as : List Val) → Val.beqs as as = true
  | [] => rfl
  | a :: as => by simp [Val.beqs, Val.beq_refl a, Val.beqs_refl as]
end

mutual
theorem Val.eq_of_beq : (a b : Val) → Val.beq a b = true → a = b
  | .int _, .int _, h | .bool _, .bool _, h => by simp [Val.beq] at h; rw [h]
  | .str _, .str _, h => by simp [Val.beq] at h; rw [Subtype.ext h]
  | .ctor d k as, .ctor d' k' bs, h => by
    simp only [Val.beq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, Val.eq_of_beqs as bs h.2]
  | .int _, .bool _, h | .int _, .str _, h | .int _, .ctor .., h | .bool _, .int _, h | .bool _, .str _, h
  | .bool _, .ctor .., h | .str _, .int _, h | .str _, .bool _, h | .str _, .ctor .., h | .ctor .., .int _, h
  | .ctor .., .bool _, h | .ctor .., .str _, h => by simp [Val.beq] at h
theorem Val.eq_of_beqs : (as bs : List Val) → Val.beqs as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [Val.beqs, Bool.and_eq_true] at h; rw [Val.eq_of_beq a b h.1, Val.eq_of_beqs as bs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Val.beqs] at h
end

theorem lookupBy_find {κ ν : Type} (f : κ → κ → Bool) (k : κ) : (xs : List (κ × ν)) →
    lookupBy f k xs = (xs.find? fun e => f k e.1).map (·.2)
  | [] => rfl
  | (k', v) :: rest => by
    cases h : f k k' <;> simp [lookupBy, h, lookupBy_find f k rest]

theorem find_unique {α : Type} {P : α → Bool} : {xs : List α} → xs.Pairwise (fun a b => ¬(P a = true ∧ P b = true)) →
    {a : α} → a ∈ xs → P a = true → xs.find? P = some a
  | b :: rest, hu, a, ha, hp => by
    rw [List.pairwise_cons] at hu
    rw [List.find?_cons]
    rcases List.mem_cons.1 ha with rfl | ha'
    · simp [hp]
    · by_cases hb : P b = true
      · exact absurd ⟨hb, hp⟩ (hu.1 a ha')
      · simp only [hb]; exact find_unique hu.2 ha' hp

theorem find_perm {α : Type} {P : α → Bool} {xs ys : List α} (hp : xs.Perm ys)
    (hu : xs.Pairwise (fun a b => ¬(P a = true ∧ P b = true))) : xs.find? P = ys.find? P := by
  have hu' := hp.pairwise hu (fun h e => h ⟨e.2, e.1⟩)
  by_cases h : ∃ a ∈ xs, P a = true
  · obtain ⟨a, ha, hpa⟩ := h
    rw [find_unique hu ha hpa, find_unique hu' (hp.mem_iff.1 ha) hpa]
  · have h1 : xs.find? P = none := List.find?_eq_none.2 fun a ha hpa => h ⟨a, ha, hpa⟩
    have h2 : ys.find? P = none := List.find?_eq_none.2 fun a ha hpa => h ⟨a, hp.mem_iff.2 ha, hpa⟩
    rw [h1, h2]

theorem natCast_beq (m n : Nat) : ((m : Int) == (n : Int)) = (m == n) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega

def EqsOk (T : Ir.TypeTable) (M : SolverModel) (L : Layout) (X0 : TermTable) : (ts : List Ty) → EqFns L ts → Prop
  | [], _ => True
  | t :: ts, (f, fs) => EqOk T M L X0 t f ∧ EqsOk T M L X0 ts fs

def EqssOk (T : Ir.TypeTable) (M : SolverModel) (L : Layout) (X0 : TermTable) : (vs : List (Alt Ty)) → EqFnss L vs → Prop
  | [], _ => True
  | a :: vs, (fs, fss) => EqsOk T M L X0 a.tys fs ∧ EqssOk T M L X0 vs fss

theorem listBeq_iff {α : Type} {f : α → α → Bool} : {xs ys : List α} →
    listBeq f xs ys = true ↔ ∃ h : xs.length = ys.length, ∀ k (hk : k < xs.length), f xs[k] (ys[k]'(h ▸ hk)) = true
  | [], [] => by simp [listBeq]
  | [], _ :: _ | _ :: _, [] => by simp [listBeq]
  | x :: xs, y :: ys => by
    simp only [listBeq, Bool.and_eq_true, listBeq_iff, List.length_cons, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨h1, h, h2⟩
      exact ⟨h, fun k hk => by cases k with
        | zero => exact h1
        | succ k => exact h2 k (by omega)⟩
    · rintro ⟨h, h2⟩
      exact ⟨h2 0 (by omega), h, fun k hk => h2 (k + 1) (by omega)⟩

theorem eqable_comparable : (t : Ty) → t.eqable T = true → t.comparable T = true
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => rfl
  | .dsl k _, h => by cases k <;> first | rfl | exact absurd h (by simp)
  | .tuple ts, h => by
    simp only [Ty.eqable_tuple, Ty.eqables_iff] at h
    rw [Ty.comparable_tuple, Ty.comparables_iff]
    exact fun t ht => eqable_comparable t (h t ht)
  | .adt i a, h => by
    simp only [Ty.eqable_adt, List.all_eq_true] at h
    exact Ty.comparable_adt_iff.2 fun v hv t ht => eqable_comparable t (h v hv t ht)
  | .list _, h | .fn .., h | .param _, h | .bag _, h | .table .., h => by simp at h
termination_by t => t.size T

end

/-- What an optional builder builds, claimed when it gives a value. -/
abbrev MadeO {α : Type} (st : Interning) (r : Option α × Interning) (P : TermTable → α → Prop) : Prop :=
  Made st r fun T o => ∀ a, o = some a → P T a

theorem OptionT.run_bind' {α β : Type} (y : OptionT B α) (f : α → OptionT B β) (st : Interning) :
    (y >>= f).run st = match y.run st with
      | (some a, st') => (f a).run st'
      | (none, st') => (none, st') := by
  simp only [bind, OptionT.bind, OptionT.run, OptionT.mk, StateT.bind]
  rcases y st with ⟨_ | _, _⟩ <;> rfl

namespace MadeO
variable {α β : Type} {st : Interning} {P Q : TermTable → α → Prop}

theorem bind {R : TermTable → β → Prop} {y : OptionT B α} {f : α → OptionT B β} (hy : MadeO st (y.run st) P)
    (hf : ∀ a st', st.tab.Le st'.tab → (∀ T, st'.tab.Le T → P T a) → MadeO st' ((f a).run st') R) :
    MadeO st ((y >>= f).run st) R := by
  rw [OptionT.run_bind']
  revert hy
  generalize y.run st = r
  obtain ⟨e, st1⟩ := r
  intro hy
  cases e with
  | none => exact ⟨hy.1, fun _ _ a h => nomatch h⟩
  | some a =>
    have h := hf a st1 hy.1 fun T hT => hy.2 T hT a rfl
    exact ⟨hy.1.trans h.1, h.2⟩

theorem ofB {x : B α} (hx : Made st (x st) P) : MadeO st ((monadLift x : OptionT B α).run st) P :=
  ⟨hx.1, fun T hT a h => by cases h; exact hx.2 T hT⟩

theorem pure {a : α} (h : ∀ T, st.tab.Le T → P T a) : MadeO st ((Pure.pure a : OptionT B α).run st) P :=
  ⟨TermTable.Le.refl _, fun T hT b hb => by cases hb; exact h T hT⟩

theorem failure : MadeO st ((failure : OptionT B α).run st) P :=
  ⟨TermTable.Le.refl _, fun _ _ _ h => nomatch h⟩

theorem mk {o : Option α} : MadeO st ((OptionT.mk (Pure.pure o : B (Option α))).run st) fun _ _ => True :=
  ⟨TermTable.Le.refl _, fun _ _ _ _ => trivial⟩

theorem mono {r : Option α × Interning} (h : MadeO st r P) (hq : ∀ T a, r.2.tab.Le T → P T a → Q T a) :
    MadeO st r Q :=
  ⟨h.1, fun T hT a ha => hq T a hT (h.2 T hT a ha)⟩

theorem mapMemM {β' : Type} {R : TermTable → β' → Prop} :
    {st : Interning} → (xs : List α) → {f : (x : α) → x ∈ xs → OptionT B β'} →
    (∀ x (hx : x ∈ xs), ∀ st' : Interning, st.tab.Le st'.tab → MadeO st' ((f x hx).run st') R) →
    MadeO st ((Tazuna.Smt.mapMemM xs f).run st) fun X ys => ∀ y ∈ ys, R X y
  | st, [], _, _ => MadeO.pure fun _ _ _ h => nomatch h
  | st, x :: xs, f, h => by
    simp only [Tazuna.Smt.mapMemM]
    refine MadeO.bind (h x List.mem_cons_self st (TermTable.Le.refl _)) fun y st1 h1 hy => ?_
    refine MadeO.bind (mapMemM xs fun z hz st' h' => h z (List.mem_cons_of_mem _ hz) st' (h1.trans h'))
      fun ys st2 h2 hys => MadeO.pure fun X hX => ?_
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hy X (h2.trans hX)
    · exact hys X hX b hb

theorem mk_bind {o : Option α} {f : α → OptionT B β} {R : TermTable → β → Prop}
    (h : ∀ a, o = some a → MadeO st ((f a).run st) R) :
    MadeO st ((OptionT.mk (Pure.pure o : B (Option α)) >>= f).run st) R := by
  rw [OptionT.run_bind']
  cases o with
  | none => exact ⟨TermTable.Le.refl _, fun _ _ _ h => nomatch h⟩
  | some a => exact h a rfl

theorem mapM {β' : Type} {f : α → OptionT B β'} {R : α → TermTable → β' → Prop} : {st : Interning} → (xs : List α) →
    (∀ x ∈ xs, ∀ st' : Interning, st.tab.Le st'.tab → MadeO st' ((f x).run st') (R x)) →
    MadeO st ((xs.mapM f).run st) fun X ys => Forall2 (fun x y => R x X y) xs ys
  | st, [], _ => by
    rw [List.mapM_nil]
    exact MadeO.pure fun _ _ => trivial
  | st, x :: xs, h => by
    rw [List.mapM_cons]
    refine MadeO.bind (h x List.mem_cons_self st (TermTable.Le.refl _)) fun y st1 h1 hy => ?_
    refine MadeO.bind (mapM xs fun z hz st' h' => h z (List.mem_cons_of_mem _ hz) st' (h1.trans h')) fun ys st2 h2 hys =>
      MadeO.pure fun X hX => ⟨hy X (h2.trans hX), hys X hX⟩

end MadeO

section
variable {T : TypeTable} {L : Layout} {dsl : (k : Dsl) → (a : List Ty) → OptionT B (Tm (L.sort (.dsl k a)))}

theorem onFirst_of {α β : Type} {P : β → Prop} {d : β} : {xs : List α} → {f : (x : α) → x ∈ xs → β} →
    P d → (∀ x hx, P (f x hx)) → P (onFirst d xs f)
  | [], _, h, _ => h
  | _ :: _, _, _, h => h _ _

theorem defaultWith_made (hdsl : ∀ k a st, MadeO st ((dsl k a).run st) fun X x => x.Valid X) :
    (t : Ty) → ∀ st, MadeO st ((defaultWith L dsl T t).run st) fun X x => x.Valid X
  | .int, st | .point _, st | .span, st => by
    rw [defaultWith]; exact MadeO.ofB ((B.int_made 0).mono fun _ _ _ h => h.1)
  | .bool, st => by rw [defaultWith]; exact MadeO.ofB ((B.lit_made false).mono fun _ _ _ h => h.1)
  | .str, st => by rw [defaultWith]; exact MadeO.ofB ((B.str_made _).mono fun _ _ _ h => h.1)
  | .dsl k a, st => by rw [defaultWith]; exact hdsl k a st
  | .fn .., st | .param _, st => by rw [defaultWith]; exact MadeO.failure
  | .id, st => by
    rw [defaultWith]
    refine MadeO.bind MadeO.mk fun _ st1 _ _ => ?_
    refine MadeO.bind (MadeO.ofB (B.int_made 0)) fun z st2 _ hz => ?_
    refine MadeO.bind (MadeO.ofB (B.str_made _)) fun s st3 h3 hs => ?_
    exact MadeO.ofB ((B.ctor_made (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (hz _ h3).1
      · exact (hs _ (TermTable.Le.refl _)).1)).mono fun _ _ _ h => h.1)
  | .tuple ts, st => by
    rw [defaultWith]
    refine MadeO.bind MadeO.mk fun _ st1 _ _ => ?_
    refine MadeO.bind (MadeO.mapMemM (R := fun X (x : Σ s, Tm s) => x.2.Valid X) ts fun u hu st' _ =>
      MadeO.bind (defaultWith_made hdsl u st') fun y st'' _ hy => MadeO.pure fun X hX => hy X hX)
      fun ys st2 _ hys => ?_
    exact MadeO.ofB ((B.ctor_made fun x hx => hys _ (TermTable.Le.refl _) x hx).mono fun _ _ _ h => h.1)
  | .adt i a, st => by
    rw [defaultWith]
    refine MadeO.bind MadeO.mk fun _ st1 _ _ => ?_
    refine MadeO.bind (P := fun X (ys : List (Σ s, Tm s)) => ∀ y ∈ ys, y.2.Valid X) ?_ fun ys st2 _ hys => ?_
    · refine onFirst_of (P := fun (x : OptionT B (List (Σ s, Tm s))) =>
        MadeO st1 (x.run st1) fun X (ys : List (Σ s, Tm s)) => ∀ y ∈ ys, y.2.Valid X)
        (MadeO.pure fun _ _ _ h => nomatch h) fun a0 _ => ?_
      exact MadeO.mapMemM (R := fun X (x : Σ s, Tm s) => x.2.Valid X) a0.tys fun u hu st' _ =>
        MadeO.bind (defaultWith_made hdsl u st') fun y st'' _ hy => MadeO.pure fun X hX => hy X hX
    · exact MadeO.ofB ((B.ctor_made fun x hx => hys _ (TermTable.Le.refl _) x hx).mono fun _ _ _ h => h.1)
  | .bag t, st | .list t, st => by
    rw [defaultWith]
    refine MadeO.bind MadeO.mk fun p st1 _ _ => ?_
    obtain ⟨_, n, dt⟩ := p
    refine MadeO.bind (defaultWith_made hdsl t st1) fun y st2 _ hy => ?_
    simp only [slotsTermO]
    refine MadeO.bind (MadeO.ofB (B.lit_made false)) fun ff st3 h3 hff => ?_
    exact MadeO.ofB ((slotsTerm_made (slotsValid_replicate
      ⟨(hff _ (TermTable.Le.refl _)).1, by simp only [SlotItems.Valid]; exact ⟨hy _ h3, trivial⟩⟩ n)).mono fun _ _ _ h => h.1)
  | .table k v, st => by
    rw [defaultWith]
    refine MadeO.bind MadeO.mk fun p st1 _ _ => ?_
    obtain ⟨_, n, dt⟩ := p
    refine MadeO.bind (defaultWith_made hdsl k st1) fun y st2 h2 hy => ?_
    refine MadeO.bind (defaultWith_made hdsl v st2) fun z st3 h3 hz => ?_
    simp only [slotsTermO]
    refine MadeO.bind (MadeO.ofB (B.lit_made false)) fun ff st4 h4 hff => ?_
    exact MadeO.ofB ((slotsTerm_made (slotsValid_replicate
      ⟨(hff _ (TermTable.Le.refl _)).1, by simp only [SlotItems.Valid]; exact ⟨hy _ (h3.trans h4), hz _ h4, trivial⟩⟩ n)).mono fun _ _ _ h => h.1)
termination_by t => t.size T

theorem defaultsWith_made (hdsl : ∀ k a st, MadeO st ((dsl k a).run st) fun X x => x.Valid X) (ts : List Ty)
    (st : Interning) : MadeO st ((defaultsWith L dsl T ts).run st) fun X ys => X.AllValid ys :=
  MadeO.mapMemM (R := fun X (x : Σ s, Tm s) => x.2.Valid X) ts fun u _ st' _ =>
    MadeO.bind (defaultWith_made hdsl u st') fun _ _ _ hy => MadeO.pure fun X hX => hy X hX

end

section
variable {T : TypeTable} {L : Layout}

theorem freshDefault_made (k : Dsl) (a : List Ty) (st : Interning) :
    MadeO st ((freshDefault L k a).run st) fun X x => x.Valid X := by
  cases k <;> simp only [freshDefault]
  all_goals first
    | exact MadeO.failure
    | exact MadeO.ofB ((B.int_made 0).mono fun _ _ _ h => h.1)
    | exact MadeO.ofB ((B.lit_made false).mono fun _ _ _ h => h.1)

theorem requestDefault_made (e : Ty) (st : Interning) :
    MadeO st ((requestDefault L T e).run st) fun X x => x.Valid X := by
  simp only [requestDefault]
  refine MadeO.bind MadeO.mk fun _ st1 _ _ => ?_
  split
  · exact MadeO.ofB ((B.ctor_made fun _ h => by simp at h).mono fun _ _ _ h => h.1)
  · refine MadeO.bind (defaultsWith_made (freshDefault_made (L := L)) _ st1) fun ys st2 _ hys => ?_
    exact MadeO.ofB ((B.ctor_made (hys _ (TermTable.Le.refl _))).mono fun _ _ _ h => h.1)

theorem defaultT_made (t : Ty) (st : Interning) : MadeO st ((defaultT L T t).run st) fun X x => x.Valid X := by
  unfold defaultT
  refine defaultWith_made (fun k a st => ?_) t st
  split
  · exact requestDefault_made _ st
  · exact MadeO.ofB ((B.int_made 0).mono fun _ _ _ h => h.1)
  · exact MadeO.ofB ((B.lit_made false).mono fun _ _ _ h => h.1)
  · exact MadeO.failure

theorem defaultsS_made : (item : List Ty) → (st : Interning) →
    MadeO st ((defaultsS L T item).run st) fun X xs => xs.Valid X
  | [], st => MadeO.pure fun _ _ => trivial
  | t :: ts, st => by
    simp only [defaultsS]
    refine MadeO.bind (defaultT_made t st) fun y st1 _ hy => ?_
    refine MadeO.bind (defaultsS_made ts st1) fun ys st2 h2 hys => MadeO.pure fun X hX => ?_
    exact ⟨hy X (h2.trans hX), hys X hX⟩

theorem MadeOk.needO {α : Type} {st : Interning} {P : TermTable → α → Prop} {r : EncodeGap} {x : OptionT B α}
    (hx : MadeO st (x.run st) P) : MadeOk st ((needO r x).run st) P := by
  simp only [Tazuna.Smt.needO]
  refine MadeOk.bind (MadeOk.ofB hx) fun o st1 _ ho => ?_
  cases o with
  | some a => exact MadeOk.pure fun T hT => ho T hT a rfl
  | none => exact MadeOk.throw

theorem MadeOk.needB {α : Type} {st : Interning} {P : TermTable → α → Prop} {r : EncodeGap} {o : Option α}
    (h : ∀ a, o = some a → ∀ T, st.tab.Le T → P T a) : MadeOk st ((Tazuna.Smt.needB r o).run st) P := by
  cases o with
  | some a => exact MadeOk.pure (h a rfl)
  | none => exact MadeOk.throw

theorem defaultItems_made (item : List Ty) (st : Interning) :
    MadeOk st ((defaultItems L T item).run st) fun X xs => xs.Valid X :=
  MadeOk.needO (defaultsS_made item st)

theorem defaultS_made (t : Ty) (st : Interning) : MadeO st ((defaultS L T t).run st) fun X x => x.Valid X :=
  defaultT_made t st

theorem collOf_made {α : Type} (E : α → List Val → Prop) {c : Ty} {item : List Ty}
    {S : List (Slot (item.map L.sort))} {hs : L.sort c = .dt (L.dtOf c)} {st : Interning} (hS : SlotsValid st.tab S) :
    MadeOk st ((collOf L T c item S hs).run st) fun X rc => rc.1.Valid X ∧ rc.2.Valid X ∧ (∀ M sv ys,
      SlotsDen X M S sv → (∀ p ∈ sv, p.2.length = item.length) → Holds2 E ys sv → X.Holds M rc.2 →
      ∃ d n dt sv' ys', collD L T c item = .ok (d, n, dt) ∧ X.den M rc.1.id = slotsVal (L.dtOf c) dt sv' ∧
        sv'.length = n ∧ (∀ p ∈ sv', p.2.length = item.length) ∧ ys'.Perm ys ∧ Holds2 E ys' sv') ∧
      ∀ M sv, SlotsDen X M S sv → (∀ p ∈ sv, p.2.length = item.length) →
        (X.Holds M rc.2 ↔ (occupied sv).length ≤ L.count c) := by
  simp only [collOf]
  refine MadeOk.bind (MadeOk.ofExcept (P := fun _ p => collD L T c item = .ok p) fun p h _ _ => h)
    fun p st1 h1 hp => ?_
  obtain ⟨d, n, dt⟩ := p
  dsimp only
  have hp' := hp _ (TermTable.Le.refl _)
  refine MadeOk.bind (defaultItems_made item st1) fun dflt st2 h2 hd => ?_
  refine MadeOk.bind (MadeOk.ofB (resize_made E d dt n (hd _ (TermTable.Le.refl _)) (hS.le (h1.trans h2))))
    fun rs st3 h3 hrs => ?_
  refine MadeOk.bind (MadeOk.ofB (slotsTerm_made (d := L.dtOf c) (dt := dt) (hrs _ (TermTable.Le.refl _)).1))
    fun r st4 h4 hr => MadeOk.pure fun X hX => ?_
  have X3 := h4.trans hX
  obtain ⟨hrv, hcv, hres⟩ := hrs X X3
  refine ⟨Tm.Valid.cast hs.symm (hr X hX).1, hcv, fun M sv ys hSd hw hy hc => ?_, fun M sv hSd hw => ?_⟩
  rotate_right
  · rw [collD_count hp', hres.2 M sv hSd (by simpa using hw)]
  obtain ⟨sv', ys', r1, r2, r3, r4, r5⟩ := hres.1 M sv ys hSd (by simpa using hw) hy hc
  exact ⟨d, n, dt, sv', ys', hp', (hr X hX).2 M sv' r1, r2, by simpa using r3, r4, r5⟩

end

section
variable {T : TypeTable} {M : SolverModel} {L : Layout}

theorem relV_beq : (t : Ty) → t.eqable T = true → (x y : t.den T) → (vx vy : Val) → RelV L t x vx → RelV L t y vy →
    Val.beq vx vy = t.deq T x y
  | .int, _, x, y, _, _, hx, hy => by
    rw [RelV, RelWith_int] at hx hy; subst hx hy; rfl
  | .span, _, x, y, _, _, hx, hy => by
    rw [RelV, RelWith_span] at hx hy; subst hx hy; rfl
  | .bool, _, x, y, _, _, hx, hy => by
    rw [RelV, RelWith_bool] at hx hy; subst hx hy; rfl
  | .str, _, x, y, _, _, hx, hy => by
    rw [RelV, RelWith_str] at hx hy; subst hx hy; rfl
  | .point _, _, x, y, _, _, hx, hy => by
    rw [RelV, RelWith_point] at hx hy; subst hx hy; rfl
  | .dsl k a, he, x, y, _, _, hx, hy => by
    cases k
    case fresh =>
      rw [RelV, RelWith_dsl] at hx hy
      change _ = Val.int (Int.ofNat x) at hx
      change _ = Val.int (Int.ofNat y) at hy
      subst hx hy
      change (Int.ofNat x == Int.ofNat y) = (Dsl.base .fresh a).2 x y
      exact ofNat_beq x y
    all_goals (simp at he)
  | .list _, he, _, _, _, _, _, _ | .fn _ _, he, _, _, _, _, _, _ | .param _, he, _, _, _, _, _, _
  | .bag _, he, _, _, _, _, _, _ | .table _ _, he, _, _, _, _, _, _ => by
    simp at he
  | .id, _, x, y, _, _, hx, hy => by
    obtain ⟨d, n, hf, ex⟩ := (RelWith_id L).1 hx
    obtain ⟨d', n', hf', ey⟩ := (RelWith_id L).1 hy
    obtain rfl := find_det hf hf'
    subst ex ey
    have hid : ∀ a b : IdV, (Ty.semWith (Dsl.val T) T .id).2 a b = decide (a = b) := fun _ _ => rfl
    cases x <;> cases y <;> simp [idVal, Val.beq, Val.beqs, hid]
    · rename_i a i b j
      by_cases hab : a = b <;> by_cases hij : i = j <;> simp [hab, hij, Int.natCast_inj]
      exact fun h => hij (Subtype.ext h)
    · rename_i a b
      by_cases hab : a = b <;> simp [hab]
      exact fun h => hab (Subtype.ext h)
  | .adt i args, he, x, y, _, _, hx, hy => by
    obtain ⟨d, n, hf, hx⟩ := (RelWith_adt L).1 hx
    obtain ⟨d', n', hf', hy⟩ := (RelWith_adt L).1 hy
    obtain rfl := find_det hf hf'
    simp only [Ty.eqable_adt, List.all_eq_true] at he
    show _ = (Ty.semWith (Dsl.val T) T (.adt i args)).2 x y; rw [Adt.beq_toAlts]
    exact altsRelMem_beq d 0 _ _
      (fun a ha t ht x' y' vx' vy' hx' hy' => relV_beq t (he a ha t ht) x' y' vx' vy' hx' hy') _ _ _ _ hx hy
  | .tuple ts, he, x, y, _, _, hx, hy => by
    obtain ⟨d, n, vals, hf, ex, hxs⟩ := (RelWith_tuple L).1 hx
    obtain ⟨d', n', vals', hf', ey, hys⟩ := (RelWith_tuple L).1 hy
    obtain rfl := find_det hf hf'
    subst ex ey
    simp only [Val.beq, BEq.rfl, Bool.true_and]
    simp only [Ty.eqable_tuple, Ty.eqables_iff] at he
    exact relsMem_beq ts _ (fun t ht x' y' vx' vy' hx' hy' => relV_beq t (he t ht) x' y' vx' vy' hx' hy') x y _ _ hxs hys
termination_by t => t.size T


theorem rel_bool {X : TermTable} (x : Ty.bool.den T) (s : Code L Ty.bool) :
    Rel M L X Ty.bool x s ↔ Tm.Valid X s ∧ X.den M s.id = .bool (Ty.toBool x) := by
  rw [Rel]; exact and_congr_right fun _ => RelWith_bool L

theorem EqOk.le {X0 X1 : TermTable} {t : Ty} {eq : EqT (L.sort t)} (h : EqOk T M L X0 t eq)
    (hle : X0.Le X1) : EqOk T M L X1 t eq :=
  fun st a b h1 ha hb => h st a b (hle.trans h1) ha hb

theorem eqOk_eq {X0 : TermTable} {t : Ty} (he : t.eqable T = true) : EqOk T M L X0 t B.eq := fun _ a b _ ha hb =>
  (B.eq_made ha hb).mono fun X _ _ h => ⟨h.1, fun x y hx hy => by
    rw [h.2 M]; exact congrArg Val.bool (relV_beq t he x y _ _ hx hy)⟩

/-- Each slot's term, related as `G` says to the slot, is what `V` says of an occupied slot's item. -/
theorem aligned_forall2 {α : Type} {E : α → List Val → Prop} {ss : List SmtSort} {s : SmtSort}
    {V : α → Val → Prop} {X : TermTable} (G : Slot ss → Tm s → Prop)
    (hG : ∀ sl q y, G sl q → X.den M sl.1.id = .bool true → E y (sl.2.dens X M) → V y (X.den M q.id)) :
    {S : List (Slot ss)} → {sv : List (Bool × List Val)} → {ys : List α} → {qs : List (Tm s)} →
    SlotsDen X M S sv → Holds2 E ys sv → Forall2 G S qs → AlignedV X M E V S qs sv ys
  | [], [], [], [], _, _, _ => trivial
  | [], [], _ :: _, [], _, h, _ => nomatch h
  | (f, xs) :: S, (false, vs) :: sv, ys, q :: qs, ⟨hf, hx, h⟩, he, ⟨_, hR⟩ =>
    ⟨hf, hx, aligned_forall2 G hG h (by simpa [Holds2, occupied] using he) hR⟩
  | (f, xs) :: S, (true, vs) :: sv, y :: ys, q :: qs, ⟨hf, hx, h⟩, he, ⟨hq, hR⟩ => by
    simp only [Holds2, occupied, ite_true, List.filterMap_cons, Ir.Forall2] at he
    exact ⟨hf, hx, he.1, hG _ q y hq hf (by rw [hx]; exact he.1), aligned_forall2 G hG h he.2 hR⟩
  | (_, _) :: _, (true, _) :: _, [], _ :: _, _, he, _ => by simp [Holds2, occupied, Ir.Forall2] at he
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => h.elim
  | _ :: _, _ :: _, _, [], _, _, h | [], [], _, _ :: _, _, _, h => h.elim

theorem forall2_qsValid {β : Type} {s : SmtSort} {G : β → Tm s → Prop} {X : TermTable} (hG : ∀ b q, G b q → q.Valid X) :
    {bs : List β} → {qs : List (Tm s)} → Forall2 G bs qs → QsValid X qs
  | [], [], _ => fun _ h => nomatch h
  | _ :: _, _ :: _, ⟨h, hs⟩ => fun q hq => by
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hG _ _ h
    · exact forall2_qsValid hG hs q hq
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem keepQs_made {X0 : TermTable} {k w : Ty} {eq : EqT (L.sort k)} (heq : EqOk T M L X0 k eq) {kt : Tm (L.sort k)} {st : Interning} (h0 : X0.Le st.tab)
    (hkt : kt.Valid st.tab) {S : List (Slot [L.sort k, L.sort w])} (hS : SlotsValid st.tab S) :
    Made st (keepQs eq kt S st) fun X qs => QsValid X qs ∧ qs.length = S.length ∧ ∀ key sv ys,
      RelV L k key (X.den M kt.id) → SlotsDen X M S sv → Holds2 (ETab L k w) ys sv →
      Aligned X M (ETab L k w) (fun e => !(k.deq T key e.1 || k.deq T e.1 key)) S qs sv ys := by
  unfold keepQs
  refine (B.mapL_made (st0 := st) (P := fun sl X q => q.Valid X ∧ ∀ key e, RelV L k key (X.den M kt.id) →
      ETab L k w e (sl.2.dens X M) → X.den M q.id = .bool !(k.deq T key e.1 || k.deq T e.1 key))
    (TermTable.Le.refl _) S fun sl hsl st' h' => ?_).mono fun X qs _ h => ⟨forall2_qsValid (fun _ _ h => h.1) h,
      (Ir.forall2_length h).symm, fun key sv ys hk hSd hy => aligned_forall2 _ (fun _ _ e hq _ he => by
        rw [hq.2 key e hk he]) hSd hy h⟩
  obtain ⟨f, kx, vx, ⟨⟩⟩ := sl
  have hkx : kx.Valid st'.tab := ((hS _ hsl).2.1).le h'
  dsimp only
  refine Made.bind' (heq st' kt kx (h0.trans h') (hkt.le h') hkx) fun a st1 h1 ha => ?_
  refine Made.bind' (heq st1 kx kt (h0.trans (h'.trans h1)) (hkx.le h1) (hkt.le (h'.trans h1))) fun b st2 h2 hb => ?_
  refine Made.bind' (B.or_made (ha _ h2).1 (hb _ (TermTable.Le.refl _)).1) fun o st3 h3 ho => ?_
  refine (B.not_made (ho _ (TermTable.Le.refl _)).1).mono fun X r hX hr => ⟨hr.1, fun key e hk he => ?_⟩
  have X3 := (Made.le (B.not_made (ho _ (TermTable.Le.refl _)).1)).trans hX
  obtain ⟨zk, zv, hz, hzk, -⟩ := he
  simp only [SlotItems.dens, List.cons.injEq] at hz
  rw [← hz.1] at hzk
  rw [hr.2 M, (ho X X3).2 M, (ha X (h2.trans (h3.trans X3))).2 key e.1 hk hzk,
    (hb X (h3.trans X3)).2 e.1 key hzk hk]
  rfl

end

section
variable {ss : List SmtSort}

theorem filterSlots_length : {S : List (Slot ss)} → {qs : List (Tm .bool)} → qs.length = S.length → (st : Interning) →
    (filterSlots S qs st).1.length = S.length
  | [], [], _, _ => rfl
  | (f, xs) :: S, q :: qs, h, st => by
    simp only [filterSlots, B.run_bind, B.run_pure, List.length_cons]
    rw [filterSlots_length (by simpa using h)]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h

theorem iteSlots_made {f : Tm .bool} : {st : Interning} → f.Valid st.tab → {T S : List (Slot ss)} →
    SlotsValid st.tab T → SlotsValid st.tab S → T.length = S.length →
    Made st (iteSlots f T S st) fun X R => SlotsValid X R ∧ R.length = S.length ∧ ∀ M b,
      X.den M f.id = .bool b → (∀ tv, b = true → SlotsDen X M T tv → SlotsDen X M R tv) ∧
        (∀ sv, b = false → SlotsDen X M S sv → SlotsDen X M R sv)
  | st, _, [], [], _, _, _ => Made.pure' fun _ _ => ⟨slotsValid_nil, rfl, fun _ _ _ => ⟨fun tv _ h => h, fun sv _ h => h⟩⟩
  | st, hf, (g, xs) :: T, (g', xs') :: S, hT, hS, hl => by
    have hT' := slotsValid_cons.1 hT
    have hS' := slotsValid_cons.1 hS
    simp only [iteSlots, List.zip_cons_cons, B.mapL]
    refine Made.bind' (Made.bind' (B.ite_made hf hT'.1.1 hS'.1.1) fun a st1 h1 ha =>
      Made.bind' (SlotItems.ite_made (hf.le h1) (hT'.1.2.le h1) (hS'.1.2.le h1)) fun r st2 h2 hr =>
        Made.pure' (Q := fun X (sl : Slot ss) => sl.1.Valid X ∧ sl.2.Valid X ∧ ∀ M,
          X.den M sl.1.id = (if (X.den M f.id).toBool then X.den M g.id else X.den M g'.id) ∧
          sl.2.dens X M = if (X.den M f.id).toBool then xs.dens X M else xs'.dens X M)
          fun X hX => ⟨(ha X (h2.trans hX)).1, (hr X hX).1, fun M => ⟨(ha X (h2.trans hX)).2 M, (hr X hX).2 M⟩⟩)
      fun sl st1 h1 hsl => ?_
    have ih := iteSlots_made (hf.le h1) (hT'.2.le h1) (hS'.2.le h1) (by simpa using hl)
    simp only [iteSlots] at ih
    refine Made.bind' ih fun R st2 h2 hR => Made.pure' fun X hX => ?_
    obtain ⟨hv1, hv2, hden⟩ := hsl X (h2.trans hX)
    obtain ⟨hRv, hRl, hRd⟩ := hR X hX
    refine ⟨slotsValid_cons.2 ⟨⟨hv1, hv2⟩, hRv⟩, by simp [hRl], fun M b hb => ⟨fun tv hbt hTd => ?_, fun sv hbf hSd => ?_⟩⟩
    · match tv, hTd with
      | (c, vs) :: tv, ⟨hc, hx, hTd⟩ =>
        subst hbt
        refine ⟨by rw [(hden M).1, hb]; exact hc, by rw [(hden M).2, hb]; exact hx, (hRd M true hb).1 tv rfl hTd⟩
    · match sv, hSd with
      | (c, vs) :: sv, ⟨hc, hx, hSd⟩ =>
        subst hbf
        refine ⟨by rw [(hden M).1, hb]; exact hc, by rw [(hden M).2, hb]; exact hx, (hRd M false hb).2 sv rfl hSd⟩
  | _, _, [], _ :: _, _, _, h | _, _, _ :: _, [], _, _, h => by simp at h

end

theorem Made.and {α : Type} {st : Interning} {r : α × Interning} {P Q : TermTable → α → Prop}
    (h1 : Made st r P) (h2 : Made st r Q) : Made st r fun T a => P T a ∧ Q T a :=
  ⟨h1.1, fun T hT => ⟨h1.2 T hT, h2.2 T hT⟩⟩

theorem Made.forall {α ι : Type} {st : Interning} {r : α × Interning} {Q : TermTable → α → Prop}
    {P : ι → TermTable → α → Prop} (h0 : Made st r Q) (h : ∀ i, Made st r (P i)) :
    Made st r fun T a => Q T a ∧ ∀ i, P i T a :=
  ⟨h0.1, fun T hT => ⟨h0.2 T hT, fun i => (h i).2 T hT⟩⟩

section
variable {T : TypeTable} {M : SolverModel} {L : Layout}

theorem putSlots_made {X0 : TermTable} {k w : Ty} {eq : EqT (L.sort k)} (heq : EqOk T M L X0 k eq) {kt : Tm (L.sort k)}
    {vt : Tm (L.sort w)} {st : Interning} (h0 : X0.Le st.tab) (hkt : kt.Valid st.tab) (hvt : vt.Valid st.tab)
    {S : List (Slot [L.sort k, L.sort w])} (hS : SlotsValid st.tab S) :
    Made st (putSlots eq S kt vt st) fun X r => SlotsValid X r.1 ∧ r.2.Valid X ∧ r.1.length = S.length ∧
      (∀ (t0 : (Ty.table k w).den T) sv ys key val, SlotsDen X M S sv → (∀ p ∈ sv, p.2.length = 2) → ys.Perm t0.1 →
        Holds2 (ETab L k w) ys sv → RelV L k key (X.den M kt.id) → RelV L w val (X.den M vt.id) → X.Holds M r.2 →
        ∃ sv' ys', SlotsDen X M r.1 sv' ∧ sv'.length = sv.length ∧ (∀ p ∈ sv', p.2.length = 2) ∧
          ys'.Perm (Builtin.tableInsert (Ty.eqV T k) (Ty.eqV_eq k) key val t0).1 ∧ Holds2 (ETab L k w) ys' sv') ∧
      ∀ (t0 : (Ty.table k w).den T) sv ys key val, SlotsDen X M S sv → ys.Perm t0.1 → Holds2 (ETab L k w) ys sv →
        RelV L k key (X.den M kt.id) →
        (X.Holds M r.2 ↔ (Builtin.tableInsert (Ty.eqV T k) (Ty.eqV_eq k) key val t0).1.length ≤ sv.length) := by
  simp only [putSlots]
  refine Made.bind' (B.lit_made true) fun tr st1 h1 htr => ?_
  refine Made.bind' (keepQs_made (w := w) heq (h0.trans h1) (hkt.le h1) (hS.le h1)) fun qs st2 h2 hqs => ?_
  have hq2 := hqs _ (TermTable.Le.refl _)
  have hF := fun key => filterSlots_made (E := ETab L k w) (P := fun e => !(k.deq T key e.1 || k.deq T e.1 key))
    (hS.le (h1.trans h2)) hq2.1
  have hF0 := filterSlots_made (E := ETab (T := T) L k w) (P := fun _ => true) (hS.le (h1.trans h2)) hq2.1
  have hL : Made st2 (filterSlots S qs st2) fun _ r => r.length = S.length :=
    ⟨hF0.1, fun _ _ => filterSlots_length hq2.2.1 st2⟩
  refine Made.bind' (Made.forall (Made.and hF0 hL) hF) fun S' st3 h3 hS' => ?_
  have hS'3 := (hS' _ (TermTable.Le.refl _)).1.1.1
  have hx : SlotItems.Valid (ss := [L.sort k, L.sort w]) st3.tab (kt, vt, ()) := by
    simp only [SlotItems.Valid]; exact ⟨hkt.le (h1.trans (h2.trans h3)), hvt.le (h1.trans (h2.trans h3)), trivial⟩
  refine Made.bind' (insertSlots_made hx ((htr _ (h2.trans h3)).1) hS'3) fun r1 st4 h4 hr1 => ?_
  obtain ⟨S'', p⟩ := r1
  dsimp only
  refine Made.bind' (B.not_made (hr1 _ (TermTable.Le.refl _)).2.1) fun np st5 h5 hnp' => Made.pure' fun X hX => ?_
  have hnp := hnp' X hX
  have X4 := h5.trans hX
  have X3 := h4.trans X4
  have X2 := h3.trans X3
  obtain ⟨hv'', hp'', hl'', hins⟩ := hr1 X X4
  refine ⟨hv'', hnp.1, ?_, fun t0 sv ys key val hSd hw hperm hh hk hv hc => ?_,
    fun t0 sv ys key val hSd hperm hh hk => ?_⟩
  · rw [hl'', (hS' X X3).1.2]
  rotate_right
  · have ha := (hqs X X2).2.2 key sv ys hk hSd hh
    obtain ⟨sv1, hS1, hh1, hsnd⟩ := ((hS' X X3).2 key).2 M sv ys ha
    have hl1 : sv1.length = sv.length := by simpa using congrArg List.length hsnd
    obtain ⟨-, hp2⟩ := hins M sv1 true ((htr X (h2.trans X2)).2 M) hS1
    rw [TermTable.Holds, hnp.2 M, hp2]
    simp only [Val.toBool, Bool.not_eq_true']
    rw [insert_exact, ← holds2_length hh1, hl1]
    have hlen : (ys.filter fun e => !(k.deq T key e.1 || k.deq T e.1 key)).length =
        (Builtin.tableRemove (Ty.deq T k) key t0).1.length := (hperm.filter _).length_eq
    simp only [Builtin.tableInsert, Ty.eqV_eq, List.length_append, List.length_singleton]
    rw [← hlen]
    omega
  · have ha := (hqs X X2).2.2 key sv ys hk hSd hh
    obtain ⟨sv1, hS1, hh1, hsnd⟩ := ((hS' X X3).2 key).2 M sv ys ha
    have hl1 : sv1.length = sv.length := by simpa using congrArg List.length hsnd
    have hw1 : ∀ p ∈ sv1, p.2.length = 2 := fun p hp' => by
      have : p.2 ∈ sv.map (·.2) := hsnd ▸ List.mem_map_of_mem hp'
      obtain ⟨q, hq, e⟩ := List.mem_map.1 this
      rw [← e]; exact hw q hq
    obtain ⟨hS2, hp2⟩ := hins M sv1 true ((htr X (h2.trans X2)).2 M) hS1
    have hfit : (insertVals (SlotItems.dens (ss := [L.sort k, L.sort w]) X M (kt, vt, ())) true sv1).2 = false := by
      have hc' := hc
      rw [TermTable.Holds, hnp.2 M, hp2] at hc'
      simpa [Val.toBool] using hc'
    obtain ⟨ys', hl', hw', hp', hh'⟩ := insertVals_rel hw1 hh1 rfl (y := (key, val)) ⟨_, _, rfl, hk, hv⟩ hfit
    refine ⟨_, ys', hS2, hl'.trans hl1, hw', hp'.trans ?_, hh'⟩
    simp only [Builtin.tableInsert, Ty.eqV_eq]
    exact ((hperm.filter _).cons _).trans (List.perm_append_singleton _ _).symm

theorem B.andT_holds {st : Interning} {a b : Tm .bool} (ha : a.Valid st.tab) (hb : b.Valid st.tab) :
    Made st (B.andT a b st) fun X r => r.Valid X ∧ ∀ M, (X.Holds M r ↔ X.Holds M a ∧ X.Holds M b) := by
  obtain ⟨⟨hle, hv⟩, hh⟩ := B.andT_spec ha hb
  refine ⟨hle, fun X hX => ⟨hv.le hX, fun M => ?_⟩⟩
  rw [TermTable.Holds.le hX hv.1, hh M, TermTable.Holds.le (hle.trans hX) ha.1, TermTable.Holds.le (hle.trans hX) hb.1]

theorem putFrom_made {X0 : TermTable} {k w : Ty} {eq : EqT (L.sort k)} (hk : EqOk T M L X0 k eq) (d dt dp : Nat)
    (hdp : ∃ m, L.find? (.tuple [k, w]) = some (dp, m)) :
    {st : Interning} → X0.Le st.tab → {P : List (Slot [.dt dp])} → SlotsValid st.tab P → {S : List (Slot [L.sort k, L.sort w])} →
    SlotsValid st.tab S →
    Made st (putFrom eq d dt dp S P st) fun X r => SlotsValid X r.1 ∧ r.2.Valid X ∧ r.1.length = S.length ∧
      (∀ lv pairs (t0 : (Ty.table k w).den T) sv ys, SlotsDen X M P lv → Holds2 (EBag L (.tuple [k, w])) pairs lv →
        SlotsDen X M S sv → (∀ p ∈ sv, p.2.length = 2) → ys.Perm t0.1 → Holds2 (ETab L k w) ys sv →
        X.Holds M r.2 →
        ∃ sv' ys', SlotsDen X M r.1 sv' ∧ sv'.length = sv.length ∧ (∀ p ∈ sv', p.2.length = 2) ∧
          ys'.Perm (pairs.foldl (fun t (key, v, ()) =>
            Builtin.tableInsert (Ty.eqV T k) (Ty.eqV_eq k) key v t) t0).1 ∧ Holds2 (ETab L k w) ys' sv') ∧
      ∀ lv pairs (t0 : (Ty.table k w).den T) sv ys, SlotsDen X M P lv → Holds2 (EBag L (.tuple [k, w])) pairs lv →
        SlotsDen X M S sv → (∀ p ∈ sv, p.2.length = 2) → ys.Perm t0.1 → Holds2 (ETab L k w) ys sv →
        (X.Holds M r.2 ↔ insertsFit (Ty.eqV T k) (Ty.eqV_eq k) sv.length pairs t0)
  | st, _, [], _, S, hS => by
    simp only [putFrom]
    refine Made.bind' tt_made fun c st1 h1 hc => Made.pure' fun X hX => ⟨hS.le (h1.trans hX), (hc X hX).1, rfl,
      fun lv pairs t0 sv ys hP hpr hSd hw hp hh _ => ?_, fun lv pairs t0 sv ys hP hpr _ _ _ _ => ?_⟩
    · match lv, hP with
      | [], _ =>
        have : pairs = [] := by cases pairs <;> simp_all [Holds2, occupied, Forall2]
        subst this
        exact ⟨sv, ys, hSd, rfl, hw, hp, hh⟩
    · match lv, hP with
      | [], _ =>
        have : pairs = [] := by cases pairs <;> simp_all [Holds2, occupied, Forall2]
        subst this
        simp only [TermTable.Holds, (hc X hX).2 M]
        exact ⟨fun _ => trivial, fun _ => rfl⟩
  | st, h0, (f, x0, ()) :: P, hPv, S, hS => by
    have hP' := slotsValid_cons.1 hPv
    have hx0 : x0.Valid st.tab := hP'.1.2.1
    simp only [putFrom]
    refine Made.bind' (B.sel_made (s := L.sort k) (k := 0) (j := 0) hx0) fun a st1 h1 ha => ?_
    refine Made.bind' (B.sel_made (s := L.sort w) (k := 0) (j := 1) (hx0.le h1)) fun b st2 h2 hb => ?_
    refine Made.bind' (putSlots_made (w := w) hk (h0.trans (h1.trans h2)) ((ha _ h2).1) (hb _ (TermTable.Le.refl _)).1 (hS.le (h1.trans h2)))
      fun r1 st3 h3 hr1 => ?_
    obtain ⟨S', c⟩ := r1
    dsimp only
    have hr1' := hr1 _ (TermTable.Le.refl _)
    have l03 := h1.trans (h2.trans h3)
    refine Made.bind' (iteSlots_made (hP'.1.1.le l03) hr1'.1 (hS.le l03) hr1'.2.2.1) fun T1 st4 h4 hT1 => ?_
    have hT1' := hT1 _ (TermTable.Le.refl _)
    refine Made.bind' (slotsTerm_made (d := d) (dt := dt) hT1'.1) fun tm st5 h5 htm => ?_
    refine Made.bind' (slotsOf_made (n := T1.length) (ss := [L.sort k, L.sort w]) (htm _ (TermTable.Le.refl _)).1)
      fun S2 st6 h6 hS2 => ?_
    have l06 := l03.trans (h4.trans (h5.trans h6))
    refine Made.bind' (putFrom_made hk d dt dp hdp (h0.trans l06) (hP'.2.le l06) (hS2 _ (TermTable.Le.refl _)).1)
      fun r2 st7 h7 hr2 => ?_
    obtain ⟨S'', c'⟩ := r2
    dsimp only
    refine Made.bind' tt_made fun t1 st8 h8 ht1 => ?_
    have l37 := h4.trans (h5.trans (h6.trans h7))
    refine Made.bind' (B.ite_made (hP'.1.1.le (l06.trans (h7.trans h8))) (hr1'.2.1.le (l37.trans h8))
      (ht1 _ (TermTable.Le.refl _)).1) fun i st9 h9 hi => ?_
    refine Made.bind' (B.andT_holds (hi _ (TermTable.Le.refl _)).1 ((hr2 _ (h8.trans h9)).2.1))
      fun r st10 h10 hr => Made.pure' fun X hX => ?_
    have X9 := h10.trans hX
    have X8 := h9.trans X9
    have X7 := h8.trans X8
    have X6 := h7.trans X7
    have X5 := h6.trans X6
    have X4 := h5.trans X5
    have X3 := h4.trans X4
    have X2 := h3.trans X3
    obtain ⟨hv2, hcv2, hl2, hrec, hrecI⟩ := hr2 X X7
    obtain ⟨-, -, hlS', hput, hputI⟩ := hr1 X X3
    obtain ⟨-, hlT1, hite⟩ := hT1 X X4
    obtain ⟨-, hlS2, hS2d⟩ := hS2 X X6
    refine ⟨hv2, (hr X hX).1, by rw [hl2, hlS2, hlT1], fun lv pairs t0 sv ys hP hpr hSd hw hp hh hc => ?_,
      fun lv pairs t0 sv ys hP hpr hSd hw hp hh => ?_⟩
    rotate_right
    · match lv, hP with
      | (bf, vs) :: lv, ⟨hf, hxs, hP⟩ =>
      have hrestI : ∀ sv1 ys1 (t1 : (Ty.table k w).den T), SlotsDen X M T1 sv1 → sv1.length = sv.length →
          (∀ p ∈ sv1, p.2.length = 2) → ys1.Perm t1.1 → Holds2 (ETab L k w) ys1 sv1 →
          ∀ pairs', Holds2 (EBag L (.tuple [k, w])) pairs' lv →
          (X.Holds M c' ↔ insertsFit (Ty.eqV T k) (Ty.eqV_eq k) sv.length pairs' t1) := by
        intro sv1 ys1 t1 hS1 hl1 hw1 hp1 hh1 pairs' hpr'
        have hS1' : SlotsDen X M S2 sv1 := hS2d M sv1 ((htm X X5).2 M sv1 hS1)
          (by rw [← slotsDen_length hS1]) hw1
        rw [← hl1]
        exact hrecI lv pairs' t1 sv1 ys1 hP hpr' hS1' hw1 hp1 hh1
      rw [(hr X hX).2 M]
      have hiI : X.Holds M i ↔ (bf = true → X.Holds M c) := by
        simp only [TermTable.Holds, (hi X X9).2 M, hf, (ht1 X (h9.trans X9)).2 M]
        cases bf <;> simp [Val.toBool]
      rw [hiI]
      cases bf with
      | true =>
        match pairs, hpr with
        | (key, val, ()) :: pairs', ⟨⟨z, hz, he⟩, hrest'⟩ =>
          subst hz
          obtain ⟨m, hfd⟩ := hdp
          obtain ⟨d', n', vals, hf', ev, zk, rest, e1, hzk, zv, rest', e2, hzv, e3⟩ := (RelWith_tuple L).1 he
          obtain rfl := find_det hfd hf'
          subst e1 e2
          simp only [RelsMem] at e3; subst e3
          have hx0d : X.den M x0.id = .ctor dp 0 [zk, zv] := by
            simp only [SlotItems.dens, List.cons.injEq] at hxs; rw [hxs.1, ev]
          have hk' : RelV L k key (X.den M a.id) := by
            rw [(ha X (h2.trans X2)).2 M, hx0d]; simpa using hzk
          have hv' : RelV L w val (X.den M b.id) := by
            rw [(hb X X2).2 M, hx0d]; simpa using hzv
          have hpI := hputI t0 sv ys key val hSd hp hh hk'
          show (_ → _) ∧ _ ↔ _ ∧ _
          constructor
          · rintro ⟨hc1, hc2⟩
            have hc1 := hc1 rfl
            obtain ⟨sv1, ys1, hS1, hl1, hw1, hp1, hh1⟩ := hput t0 sv ys key val hSd hw hp hh hk' hv' hc1
            exact ⟨hpI.1 hc1, (hrestI sv1 ys1 _ ((hite M true hf).1 sv1 rfl hS1) hl1 hw1 hp1 hh1 pairs' hrest').1 hc2⟩
          · rintro ⟨hc1, hc2⟩
            have hc1 := hpI.2 hc1
            obtain ⟨sv1, ys1, hS1, hl1, hw1, hp1, hh1⟩ := hput t0 sv ys key val hSd hw hp hh hk' hv' hc1
            exact ⟨fun _ => hc1, (hrestI sv1 ys1 _ ((hite M true hf).1 sv1 rfl hS1) hl1 hw1 hp1 hh1 pairs' hrest').2 hc2⟩
      | false =>
        rw [hrestI sv ys t0 ((hite M false hf).2 sv rfl hSd) rfl hw hp hh pairs (by simpa [Holds2, occupied] using hpr)]
        exact ⟨fun h => h.2, fun h => ⟨fun e => (nomatch e), h⟩⟩
    match lv, hP with
    | (bf, vs) :: lv, ⟨hf, hxs, hP⟩ =>
    obtain ⟨hci, hcc⟩ := ((hr X hX).2 M).1 hc
    have hrest : ∀ sv1 ys1 (t1 : (Ty.table k w).den T), SlotsDen X M T1 sv1 → sv1.length = sv.length →
        (∀ p ∈ sv1, p.2.length = 2) → ys1.Perm t1.1 → Holds2 (ETab L k w) ys1 sv1 →
        ∀ pairs', Holds2 (EBag L (.tuple [k, w])) pairs' lv →
        ∃ sv' ys', SlotsDen X M S'' sv' ∧ sv'.length = sv.length ∧ (∀ p ∈ sv', p.2.length = 2) ∧
          ys'.Perm (pairs'.foldl (fun t (key, v, ()) =>
            Builtin.tableInsert (Ty.eqV T k) (Ty.eqV_eq k) key v t) t1).1 ∧ Holds2 (ETab L k w) ys' sv' := by
      intro sv1 ys1 t1 hS1 hl1 hw1 hp1 hh1 pairs' hpr'
      have hS1' : SlotsDen X M S2 sv1 := hS2d M sv1 ((htm X X5).2 M sv1 hS1)
        (by rw [← slotsDen_length hS1]) hw1
      obtain ⟨sv2, ys2, r1, r2, r3, r4, r5⟩ := hrec lv pairs' t1 sv1 ys1 hP hpr' hS1' hw1 hp1 hh1 hcc
      exact ⟨sv2, ys2, r1, r2.trans hl1, r3, r4, r5⟩
    have hlen : S'.length = S.length := by rw [hlS']
    cases bf with
    | true =>
      have hci' : X.Holds M c := by
        have := hci
        rw [TermTable.Holds, (hi X X9).2 M, hf] at this
        exact this
      match pairs, hpr with
      | (key, val, ()) :: pairs', ⟨⟨z, hz, he⟩, hrest'⟩ =>
        subst hz
        obtain ⟨m, hfd⟩ := hdp
        obtain ⟨d', n', vals, hf', ev, zk, rest, e1, hzk, zv, rest', e2, hzv, e3⟩ := (RelWith_tuple L).1 he
        obtain rfl := find_det hfd hf'
        subst e1 e2
        simp only [RelsMem] at e3; subst e3
        have hx0d : X.den M x0.id = .ctor dp 0 [zk, zv] := by
          simp only [SlotItems.dens, List.cons.injEq] at hxs; rw [hxs.1, ev]
        have hk' : RelV L k key (X.den M a.id) := by
          rw [(ha X (h2.trans X2)).2 M, hx0d]; simpa using hzk
        have hv' : RelV L w val (X.den M b.id) := by
          rw [(hb X X2).2 M, hx0d]; simpa using hzv
        obtain ⟨sv1, ys1, hS1, hl1, hw1, hp1, hh1⟩ := hput t0 sv ys key val hSd hw hp hh hk' hv' hci'
        have hI := (hite M true hf).1 sv1 rfl hS1
        exact hrest sv1 ys1 _ hI hl1 hw1 hp1 hh1 pairs' hrest'
    | false =>
      have hI := (hite M false hf).2 sv rfl hSd
      exact hrest sv ys t0 hI rfl hw hp hh pairs (by simpa [Holds2, occupied] using hpr)

theorem hitQs_made {X0 : TermTable} {k : Ty} {ss : List SmtSort} {eq : EqT (L.sort k)} (heq : EqOk T M L X0 k eq) {kt : Tm (L.sort k)}
    {st : Interning} (h0 : X0.Le st.tab) (hkt : kt.Valid st.tab) {S : List (Slot (L.sort k :: ss))} (hS : SlotsValid st.tab S)
    {α : Type} {E : α → List Val → Prop} (π : α → k.den T)
    (hE : ∀ y vs, E y vs → ∃ z rest, vs = z :: rest ∧ RelV L k (π y) z) :
    Made st (hitQs eq kt S st) fun X qs => QsValid X qs ∧ qs.length = S.length ∧ ∀ key sv ys,
      RelV L k key (X.den M kt.id) → SlotsDen X M S sv → Holds2 E ys sv →
      Aligned X M E (fun y => k.deq T key (π y)) S qs sv ys := by
  unfold hitQs
  refine (B.mapL_made (st0 := st) (P := fun sl X q => q.Valid X ∧ ∀ key y, RelV L k key (X.den M kt.id) →
      E y (sl.2.dens X M) → X.den M q.id = .bool (k.deq T key (π y)))
    (TermTable.Le.refl _) S fun sl hsl st' h' => ?_).mono fun X qs _ h => ⟨forall2_qsValid (fun _ _ h => h.1) h,
      (Ir.forall2_length h).symm, fun key sv ys hk hSd hy => aligned_forall2 _ (fun _ _ y hq _ he => by
        rw [hq.2 key y hk he]) hSd hy h⟩
  obtain ⟨f, kx, rest⟩ := sl
  have hkx : kx.Valid st'.tab := ((hS _ hsl).2.1).le h'
  refine (heq st' kt kx (h0.trans h') (hkt.le h') hkx).mono fun X q _ hq => ⟨hq.1, fun key y hk he => ?_⟩
  obtain ⟨z, r, hz, hzr⟩ := hE y _ he
  simp only [SlotItems.dens, List.cons.injEq] at hz
  rw [← hz.1] at hzr
  exact hq.2 key (π y) hk hzr

theorem pickT_made {ss : List SmtSort} {s : SmtSort} {α : Type} {E : α → List Val → Prop} {P : α → Bool}
    (R : SlotItems ss → Tm s) (V : α → Val → Prop) {dflt : Tm s} :
    {st : Interning} → dflt.Valid st.tab → {S : List (Slot ss)} → {qs : List (Tm .bool)} → SlotsValid st.tab S →
    QsValid st.tab qs → (∀ sl ∈ S, (R sl.2).Valid st.tab) →
    Made st (pickT dflt (List.zipWith (fun sl q => (sl.1, q, R sl.2)) S qs) st) fun X r => r.Valid X ∧
      ∀ sv ys, Aligned X M E P S qs sv ys → (∀ y (xs : SlotItems ss), E y (xs.dens X M) → V y (X.den M (R xs).id)) →
        ∀ y, ys.find? P = some y → V y (X.den M r.id)
  | st, hd, (f, xs) :: S, q :: qs, hS, hq, hR => by
    have hS' := slotsValid_cons.1 hS
    simp only [List.zipWith_cons_cons, pickT]
    refine Made.bind' (B.and_made hS'.1.1 (hq q List.mem_cons_self)) fun c st1 h1 hc => ?_
    refine Made.bind' (pickT_made (E := E) (P := P) R V (hd.le h1) (hS'.2.le h1) (QsValid.le (fun q' h' => hq q' (List.mem_cons_of_mem _ h')) h1)
      fun sl hsl => (hR sl (List.mem_cons_of_mem _ hsl)).le h1) fun r st2 h2 hr => ?_
    refine (B.ite_made (hc _ h2).1 ((hR _ List.mem_cons_self).le (h1.trans h2)) (hr _ (TermTable.Le.refl _)).1).mono
      fun X i hX hi => ⟨hi.1, fun sv ys hA hRV y hy => ?_⟩
    have X2 := (Made.le (B.ite_made (hc _ h2).1 ((hR _ List.mem_cons_self).le (h1.trans h2))
      (hr _ (TermTable.Le.refl _)).1)).trans hX
    rw [hi.2 M, (hc X (h2.trans X2)).2 M]
    match sv, ys, hA with
    | (false, vs) :: sv, ys, ⟨hf, _, hA⟩ =>
      simp only [hf, Val.toBool, Bool.false_and]
      exact (hr X X2).2 sv ys hA hRV y hy
    | (true, vs) :: sv, y' :: ys, ⟨hf, hx, he, hqy, hA⟩ =>
      simp only [hf, hqy, Val.toBool, Bool.true_and]
      rw [List.find?_cons] at hy
      cases hp : P y' with
      | true => simp only [hp, Option.some.injEq] at hy ⊢; subst hy; exact hRV _ xs (hx ▸ he)
      | false => simp only [hp] at hy ⊢; exact (hr X X2).2 sv ys hA hRV y hy
  | st, hd, [], qs, _, _, _ => by
    simp only [List.zipWith_nil_left, pickT]
    refine Made.pure' fun X hX => ⟨hd.le hX, fun sv ys hA _ y hy => ?_⟩
    match qs, sv, ys, hA with
    | [], [], [], _ => simp at hy
  | st, hd, _ :: _, [], _, _, _ => by
    simp only [List.zipWith_nil_right, pickT]
    refine Made.pure' fun X hX => ⟨hd.le hX, fun sv ys hA _ y hy => ?_⟩
    match sv, hA with
    | [], h => exact h.elim
    | (false, _) :: _, h => exact h.elim
    | (true, _) :: _, h => exact (by cases ys <;> exact h.elim)

theorem lookupT_made {X0 : TermTable} {k w : Ty} {eq : EqT (L.sort k)} (heq : EqOk T M L X0 k eq) (hc : k.comparable T = true)
    {kt : Tm (L.sort k)} {dv : Tm (L.sort w)} {st : Interning} (h0 : X0.Le st.tab) (hkt : kt.Valid st.tab) (hdv : dv.Valid st.tab)
    {S : List (Slot [L.sort k, L.sort w])} (hS : SlotsValid st.tab S) :
    Made st (lookupT eq kt dv S st) fun X r => r.1.Valid X ∧ r.2.Valid X ∧ ∀ (x : (Ty.table k w).den T) key sv ys,
      SlotsDen X M S sv → ys.Perm x.1 → Holds2 (ETab L k w) ys sv → RelV L k key (X.den M kt.id) →
      X.den M r.1.id = .bool (lookupBy (Ty.deq T k) key x.1).isSome ∧
        ∀ val, lookupBy (Ty.deq T k) key x.1 = some val → RelV L w val (X.den M r.2.id) := by
  simp only [lookupT]
  have hE : ∀ (y : k.den T × w.den T) vs, ETab L k w y vs → ∃ z rest, vs = z :: rest ∧ RelV L k y.1 z :=
    fun _ _ ⟨zk, zv, h, hk, _⟩ => ⟨zk, [zv], h, hk⟩
  refine Made.bind' (hitQs_made heq h0 hkt hS Prod.fst hE) fun qs st1 h1 hqs => ?_
  have hq1 := hqs _ (TermTable.Le.refl _)
  let Pk : k.den T → k.den T × w.den T → Bool := fun key e => k.deq T key e.1
  have hA := fun key => anySlotT_made (E := ETab (T := T) L k w) (P := Pk key) (hS.le h1) hq1.1
  have hA0 := anySlotT_made (E := ETab (T := T) L k w) (P := fun _ => true) (hS.le h1) hq1.1
  refine Made.bind' (Made.forall hA0 hA) fun a st2 h2 ha => ?_
  have hR : ∀ sl ∈ S, (sl.2.2.1 : Tm (L.sort w)).Valid st2.tab := fun sl hsl => ((hS sl hsl).2.2.1).le (h1.trans h2)
  have hP := fun key => pickT_made (M := M) (E := ETab (T := T) L k w) (P := Pk key)
    (fun (xs : SlotItems [L.sort k, L.sort w]) => xs.2.1) (fun y v => RelV L w y.2 v) (hdv.le (h1.trans h2))
    (hS.le (h1.trans h2)) (hq1.1.le h2) hR
  have hP0 := pickT_made (M := M) (E := ETab (T := T) L k w) (P := fun _ => true)
    (fun (xs : SlotItems [L.sort k, L.sort w]) => xs.2.1) (fun _ _ => True) (hdv.le (h1.trans h2))
    (hS.le (h1.trans h2)) (hq1.1.le h2) hR
  refine Made.bind' (Made.forall hP0 hP) fun r st3 h3 hr => Made.pure' fun X hX => ?_
  refine ⟨(ha X (h3.trans hX)).1.1, (hr X hX).1.1, fun x key sv ys hSd hperm hh hk => ?_⟩
  have hal := (hqs X (h2.trans (h3.trans hX))).2.2 key sv ys hk hSd hh
  have hu : ys.Pairwise (fun a b => ¬(Pk key a = true ∧ Pk key b = true)) := by
    refine (hperm.symm.pairwise x.2 fun h => ⟨h.2, h.1⟩).imp ?_
    intro a b hab hp
    have := Ty.deq_trans hc (Ty.deq_symm hc hp.1) hp.2
    simp [hab.1] at this
  have hfind : lookupBy (Ty.deq T k) key x.1 = (ys.find? (Pk key)).map (·.2) := by
    rw [lookupBy_find]; exact congrArg _ (find_perm hperm.symm (hperm.pairwise hu fun h e => h ⟨e.2, e.1⟩))
  refine ⟨?_, fun val hv => ?_⟩
  · rw [((ha X (h3.trans hX)).2 key).2 M sv ys hal, hfind, Option.isSome_map]
    congr 1
    cases hf : ys.find? (Pk key) with
    | none =>
      simp only [Option.isSome_none, Bool.eq_false_iff]
      intro hany
      obtain ⟨a, ha, hpa⟩ := List.any_eq_true.1 hany
      exact List.find?_eq_none.1 hf a ha hpa
    | some y => simp only [Option.isSome_some, List.any_eq_true]; exact ⟨y, List.mem_of_find?_eq_some hf,
        List.find?_some hf⟩
  · rw [hfind] at hv
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hv
    refine ((hr X hX).2 key).2 sv ys hal ?_ y hy
    intro e xs he
    obtain ⟨zk, zv, hxs, -, hzv⟩ := he
    obtain ⟨tk, tv, ⟨⟩⟩ := xs
    simp only [SlotItems.dens, List.cons.injEq] at hxs
    rw [hxs.2.1]; exact hzv

theorem countEqT_made {X0 : TermTable} {a : Ty} {eq : EqT (L.sort a)} (heq : EqOk T M L X0 a eq) {x : Tm (L.sort a)} {st : Interning} (h0 : X0.Le st.tab)
    (hx : x.Valid st.tab) {S : List (Slot [L.sort a])} (hS : SlotsValid st.tab S) :
    Made st (countEqT eq x S st) fun X r => r.Valid X ∧ ∀ z sv ys, RelV L a z (X.den M x.id) → SlotsDen X M S sv →
      Holds2 (EBag L a) ys sv → X.den M r.id = .int (ys.filter (Ty.deq T a z)).length := by
  simp only [countEqT]
  have hE : ∀ (y : a.den T) vs, EBag L a y vs → ∃ z rest, vs = z :: rest ∧ RelV L a (id y) z :=
    fun _ _ ⟨z, h, hz⟩ => ⟨z, [], h, hz⟩
  refine Made.bind' (hitQs_made heq h0 hx hS id hE) fun qs st1 h1 hqs => ?_
  have hq1 := hqs _ (TermTable.Le.refl _)
  have hC := fun z => countT_made (E := EBag (T := T) L a) (P := Ty.deq T a z) (hS.le h1) hq1.1
  have hC0 := countT_made (E := EBag (T := T) L a) (P := fun _ => true) (hS.le h1) hq1.1
  refine (Made.forall hC0 hC).mono fun X r hX h => ⟨h.1.1, fun z sv ys hz hSd hh => ?_⟩
  exact (h.2 z).2 M sv ys ((hqs X (hC0.1.trans hX)).2.2 z sv ys hz hSd hh)

theorem fieldsEqT_made {X0 : TermTable} (d k : Nat) : (ts : List Ty) → {fs : EqFns L ts} → EqsOk T M L X0 ts fs → (j : Nat) →
    {st : Interning} → X0.Le st.tab → {a b : Tm (.dt d)} → a.Valid st.tab → b.Valid st.tab →
    Made st (fieldsEqT L d k j ts fs a b st) fun X r => r.Valid X ∧ ∀ (x y : Ty.dens T ts) (pa pb va vb : List Val),
      X.den M a.id = .ctor d k (pa ++ va) → X.den M b.id = .ctor d k (pb ++ vb) → pa.length = j → pb.length = j →
      RelVs L ts x va → RelVs L ts y vb → X.den M r.id = .bool ((Ty.semsWith (Dsl.val T) T ts).2 x y)
  | [], _, _, _, st, _, _, _, _, _ => by
    simp only [fieldsEqT]
    exact (B.lit_made true).mono fun X r _ h => ⟨h.1, fun _ _ _ _ _ _ _ _ _ _ _ _ => h.2 M⟩
  | t :: ts, (f, fs), ⟨hf, hfs⟩, j, st, h0, a, b, ha, hb => by
    simp only [fieldsEqT]
    refine Made.bind' (B.sel_made (s := L.sort t) (k := k) (j := j) ha) fun sa st1 h1 hsa => ?_
    refine Made.bind' (B.sel_made (s := L.sort t) (k := k) (j := j) (hb.le h1)) fun sb st2 h2 hsb => ?_
    refine Made.bind' (hf st2 sa sb (h0.trans (h1.trans h2)) ((hsa _ h2).1) (hsb _ (TermTable.Le.refl _)).1) fun e st3 h3 he => ?_
    refine Made.bind' (fieldsEqT_made d k ts hfs (j + 1) (h0.trans (h1.trans (h2.trans h3))) (ha.le (h1.trans (h2.trans h3)))
      (hb.le (h1.trans (h2.trans h3)))) fun r st4 h4 hr => ?_
    refine (B.and_made ((he _ h4).1) (hr _ (TermTable.Le.refl _)).1).mono fun X o hX ho =>
      ⟨ho.1, fun x y pa pb va vb ea eb hpa hpb hx hy => ?_⟩
    have X4 := (Made.le (B.and_made ((he _ h4).1) (hr _ (TermTable.Le.refl _)).1)).trans hX
    obtain ⟨x, xs⟩ := x
    obtain ⟨y, ys⟩ := y
    obtain ⟨v, va, rfl, hx, hxs⟩ := hx
    obtain ⟨w, vb, rfl, hy, hys⟩ := hy
    have sa' : X.den M sa.id = v := by
      rw [(hsa X (h2.trans (h3.trans (h4.trans X4)))).2 M, ea]; simp [SolverModel.sel, ← hpa]
    have sb' : X.den M sb.id = w := by
      rw [(hsb X (h3.trans (h4.trans X4))).2 M, eb]; simp [SolverModel.sel, ← hpb]
    have e := (hr X X4).2 xs ys (pa ++ [v]) (pb ++ [w]) va vb (by simpa using ea) (by simpa using eb)
      (by simp [hpa]) (by simp [hpb]) hxs hys
    have hfe := (he X (h4.trans X4)).2 x y (sa' ▸ hx) (sb' ▸ hy)
    rw [ho.2 M, e, hfe]; rfl

theorem altsEqT_made {X0 : TermTable} (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → {fss : EqFnss L vs} → EqssOk T M L X0 vs fss →
    {st : Interning} → X0.Le st.tab → {a b : Tm (.dt d)} → a.Valid st.tab → b.Valid st.tab →
    Made st (altsEqT L d k vs fss a b st) fun X r => r.Valid X ∧
      (((∃ j vs, X.den M a.id = .ctor d j vs ∧ j < k) ∨ (∃ j vs, X.den M b.id = .ctor d j vs ∧ j < k)) →
        X.den M r.id = .bool false) ∧
      ∀ x y, RelAlts L d k vs x (X.den M a.id) → RelAlts L d k vs y (X.den M b.id) →
        X.den M r.id = .bool ((Ty.semAltsWith (Dsl.val T) T vs).2 x y)
  | _, [], _, _, st, _, _, _, _, _ => by
    simp only [altsEqT]
    exact (B.lit_made false).mono fun X r _ h => ⟨h.1, fun _ => h.2 M, fun x _ _ _ => nomatch x⟩
  | k, ⟨_, fs⟩ :: vs, (gs, fss), ⟨hgs, hfss⟩, st, h0, a, b, ha, hb => by
    simp only [altsEqT]
    refine Made.bind' (B.is_made (k := k) ha) fun ia st1 h1 hia => ?_
    refine Made.bind' (B.is_made (k := k) (hb.le h1)) fun ib st2 h2 hib => ?_
    refine Made.bind' (fieldsEqT_made d k _ hgs 0 (h0.trans (h1.trans h2)) (ha.le (h1.trans h2)) (hb.le (h1.trans h2))) fun fe st3 h3 hfe => ?_
    refine Made.bind' (B.and_made ((hib _ h3).1) (hfe _ (TermTable.Le.refl _)).1) fun c1 st4 h4 hc1 => ?_
    refine Made.bind' (B.and_made ((hia _ (h2.trans (h3.trans h4))).1) (hc1 _ (TermTable.Le.refl _)).1)
      fun c2 st5 h5 hc2 => ?_
    have l5 := h1.trans (h2.trans (h3.trans (h4.trans h5)))
    refine Made.bind' (altsEqT_made d (k + 1) vs hfss (h0.trans l5) (ha.le l5) (hb.le l5)) fun r st6 h6 hr => ?_
    refine (B.or_made ((hc2 _ h6).1) (hr _ (TermTable.Le.refl _)).1).mono fun X o hX ho => ⟨ho.1, ?_, ?_⟩
    all_goals
      have X6 := (Made.le (B.or_made ((hc2 _ h6).1) (hr _ (TermTable.Le.refl _)).1)).trans hX
      have X5 := h6.trans X6
      have X4 := h5.trans X5
      have X3 := h4.trans X4
      have X2 := h3.trans X3
      have X1 := h2.trans X2
      rw [ho.2 M, (hc2 X X5).2 M, (hc1 X X4).2 M, (hia X X1).2 M, (hib X X2).2 M]
    · intro h
      have e := (hr X X6).2.1 (by
        rcases h with ⟨j, vs, h, hj⟩ | ⟨j, vs, h, hj⟩
        · exact .inl ⟨j, vs, h, by omega⟩
        · exact .inr ⟨j, vs, h, by omega⟩)
      rcases h with ⟨j, vs, h, hj⟩ | ⟨j, vs, h, hj⟩ <;>
        simp [e, h, Val.toBool, Val.is, Nat.ne_of_lt hj]
    · intro x y hx hy
      match x, y, hx, hy with
      | .inl x, .inl y, ⟨va, ea, hx⟩, ⟨vb, eb, hy⟩ =>
        have e1 := (hfe X X3).2 x y [] [] va vb (by simpa using ea) (by simpa using eb) rfl rfl hx hy
        have e2 := (hr X X6).2.1 (.inl ⟨k, va, by simpa using ea, by omega⟩)
        rw [show (Ty.semAltsWith (Dsl.val T) T (⟨_, fs⟩ :: vs)).2 (.inl x) (.inl y) =
          (Ty.semsWith (Dsl.val T) T (fs.map Field.ty)).2 x y from rfl]
        simp only [ea, eb, e1, e2, Val.toBool, Val.is]
        simp
      | .inr x, .inr y, hx, hy =>
        obtain ⟨j, va, ea, hj⟩ := relAlts_index d (k + 1) vs x _ hx
        have e := (hr X X6).2.2 x y hx hy
        simp [ea, e, Val.toBool, Val.is, Ty.semAltsWith_cons, Carrier.sum, show j ≠ k by omega]
      | .inl _, .inr y, ⟨va, ea, _⟩, hy =>
        obtain ⟨j, vb, eb, hj⟩ := relAlts_index d (k + 1) vs y _ hy
        have e := (hr X X6).2.1 (.inl ⟨k, va, by simpa using ea, by omega⟩)
        simp [ea, eb, e, Val.toBool, Val.is, Ty.semAltsWith_cons, Carrier.sum, show j ≠ k by omega]
      | .inr x, .inl _, hx, ⟨vb, eb, _⟩ =>
        obtain ⟨j, va, ea, hj⟩ := relAlts_index d (k + 1) vs x _ hx
        have e := (hr X X6).2.1 (.inr ⟨k, vb, by simpa using eb, by omega⟩)
        simp [ea, eb, e, Val.toBool, Val.is, Ty.semAltsWith_cons, Carrier.sum, show j ≠ k by omega]

theorem bagEqT_made {X0 : TermTable} {a : Ty} {eq : EqT (L.sort a)} (heq : EqOk T M L X0 a eq) {st : Interning} (h0 : X0.Le st.tab)
    {A B' : List (Slot [L.sort a])} (hA : SlotsValid st.tab A) (hB : SlotsValid st.tab B') :
    Made st (bagEqT eq A B' st) fun X r => r.Valid X ∧ ∀ svA ysA svB ysB, SlotsDen X M A svA →
      Holds2 (EBag L a) ysA svA → SlotsDen X M B' svB → Holds2 (EBag L a) ysB svB →
      X.den M r.id = .bool (bagBeq (Ty.deq T a) ysA ysB) := by
  simp only [bagEqT]
  refine Made.bind' (sizeT_made hA) fun sA st1 h1 hsA => ?_
  refine Made.bind' (sizeT_made (hB.le h1)) fun sB st2 h2 hsB => ?_
  refine Made.bind' (B.eq_made ((hsA _ h2).1) (hsB _ (TermTable.Le.refl _)).1) fun e1 st3 h3 he1 => ?_
  have l3 := h1.trans (h2.trans h3)
  refine Made.bind' (B.mapL_made (st0 := st3) (P := fun sl X q => q.Valid X ∧ ∀ z svA ysA svB ysB,
      RelV L a z (X.den M sl.2.1.id) → SlotsDen X M A svA → Holds2 (EBag L a) ysA svA → SlotsDen X M B' svB →
      Holds2 (EBag L a) ysB svB → X.den M q.id = .bool (countBy (Ty.deq T a) z ysA == countBy (Ty.deq T a) z ysB))
    (TermTable.Le.refl _) A fun sl hsl st' h' => ?_) fun qs st4 h4 hqs => ?_
  · have hx : (sl.2.1 : Tm (L.sort a)).Valid st'.tab := ((hA sl hsl).2.1).le (l3.trans h')
    refine Made.bind' (countEqT_made heq (h0.trans (l3.trans h')) hx (hA.le (l3.trans h'))) fun c1 st5 h5 hc1 => ?_
    refine Made.bind' (countEqT_made heq (h0.trans (l3.trans (h'.trans h5))) (hx.le h5) (hB.le (l3.trans (h'.trans h5)))) fun c2 st6 h6 hc2 => ?_
    refine (B.eq_made ((hc1 _ h6).1) (hc2 _ (TermTable.Le.refl _)).1).mono fun X q hX hq =>
      ⟨hq.1, fun z svA ysA svB ysB hz hSA hhA hSB hhB => ?_⟩
    have X6 := (Made.le (B.eq_made ((hc1 _ h6).1) (hc2 _ (TermTable.Le.refl _)).1)).trans hX
    rw [hq.2 M, (hc1 X (h6.trans X6)).2 z svA ysA hz hSA hhA, (hc2 X X6).2 z svB ysB hz hSB hhB]
    show Val.bool (Val.beq _ _) = _
    simp only [Val.beq, countBy, natCast_beq]
  have hq4 := hqs _ (TermTable.Le.refl _)
  have hqv : QsValid st4.tab qs := forall2_qsValid (fun _ _ h => h.1) hq4
  let Pz : List (a.den T) → List (a.den T) → a.den T → Bool := fun ysA ysB z =>
    countBy (Ty.deq T a) z ysA == countBy (Ty.deq T a) z ysB
  have hAl := fun (p : List (a.den T) × List (a.den T)) =>
    allSlotT_made (E := EBag (T := T) L a) (P := Pz p.1 p.2) (hA.le (l3.trans h4)) hqv
  have hAl0 := allSlotT_made (E := EBag (T := T) L a) (P := fun _ => true) (hA.le (l3.trans h4)) hqv
  refine Made.bind' (Made.forall hAl0 hAl) fun al st5 h5 hal => ?_
  refine (B.and_made ((he1 _ (h4.trans h5)).1) (hal _ (TermTable.Le.refl _)).1.1).mono fun X r hX hr =>
    ⟨hr.1, fun svA ysA svB ysB hSA hhA hSB hhB => ?_⟩
  have X5 := (Made.le (B.and_made ((he1 _ (h4.trans h5)).1) (hal _ (TermTable.Le.refl _)).1.1)).trans hX
  have X4 := h5.trans X5
  have X3 := h4.trans X4
  have hal' : AlignedV X M (EBag L a) (fun y v => v = .bool (Pz ysA ysB y)) A qs svA ysA :=
    aligned_forall2 _ (fun sl q y hq _ he => by
      obtain ⟨w, hw, hyw⟩ := he
      rcases sl with ⟨f, t, ⟨⟩⟩
      simp only [SlotItems.dens, List.cons.injEq] at hw
      rw [← hw.1] at hyw
      exact hq.2 y svA ysA svB ysB hyw hSA hhA hSB hhB) hSA hhA (hqs X X4)
  rw [hr.2 M, (he1 X X3).2 M, (hsA X (h2.trans (h3.trans X3))).2 M svA hSA, (hsB X (h3.trans X3)).2 M svB hSB,
    (((hal X X5).2 (ysA, ysB)).2 M).2 svA ysA hal', ← holds2_length hhA, ← holds2_length hhB]
  show Val.bool (Val.beq _ _ && _) = _
  simp only [Val.beq, Val.toBool, natCast_beq, bagBeq]
  rfl

theorem bagEq_ok {X0 : TermTable} {a : Ty} {f : EqT (L.sort a)} (heq : EqOk T M L X0 a f) {d n dt : Nat}
    (h1 : collD L T (.bag a) [a] = .ok (d, n, dt)) : EqOk T M L X0 (.bag a) (fun x y => do
      bagEqT f (← slotsOf (L.dtOf (.bag a)) dt n [L.sort a] x) (← slotsOf (L.dtOf (.bag a)) dt n [L.sort a] y)) := by
  intro st sa sb h0 ha hb
  refine Made.bind' (slotsOf_made (n := n) (ss := [L.sort a]) (dt := dt) ha) fun SA st1 h1' hSA => ?_
  refine Made.bind' (slotsOf_made (n := n) (ss := [L.sort a]) (dt := dt) (hb.le h1')) fun SB st2 h2 hSB => ?_
  refine (bagEqT_made heq (h0.trans (h1'.trans h2)) ((hSA _ h2).1) (hSB _ (TermTable.Le.refl _)).1).mono fun X r hX hr =>
    ⟨hr.1, fun x y hx hy => ?_⟩
  have X2 := (Made.le (bagEqT_made heq (h0.trans (h1'.trans h2)) ((hSA _ h2).1) (hSB _ (TermTable.Le.refl _)).1)).trans hX
  obtain ⟨svA, ysA, eA, hlA, hwA, hpA, hhA⟩ := bag_view (M := M) (b := sa) ⟨ha.le (h1'.trans (h2.trans X2)), hx⟩ h1
  obtain ⟨svB, ysB, eB, hlB, hwB, hpB, hhB⟩ := bag_view (M := M) (b := sb) ⟨hb.le (h1'.trans (h2.trans X2)), hy⟩ h1
  rw [hr.2 svA ysA svB ysB ((hSA X (h2.trans X2)).2.2 M svA eA hlA hwA) hhA ((hSB X X2).2.2 M svB eB hlB hwB) hhB]
  show _ = Val.bool (bagBeq (Ty.deq T a) x y)
  rw [← bagBeq_perm _ hpA hpB]

/-- Whether a table entry's key is found in `y` with an equal value. -/
abbrev entryIn {k v : Ty} (y : (Ty.table k v).den T) (e : k.den T × v.den T) : Bool :=
  match lookupBy (Ty.deq T k) e.1 y.1 with
  | some w => Ty.deq T v e.2 w
  | none => false

theorem tableEqT_made {X0 : TermTable} {k v : Ty} {keq : EqT (L.sort k)} {eq : EqT (L.sort v)} (hkeq : EqOk T M L X0 k keq)
    (hc : k.comparable T = true) (heq : EqOk T M L X0 v eq) {dv : Tm (L.sort v)} {st : Interning} (h0 : X0.Le st.tab) (hdv : dv.Valid st.tab)
    {A B' : List (Slot [L.sort k, L.sort v])} (hA : SlotsValid st.tab A) (hB : SlotsValid st.tab B') :
    Made st (tableEqT keq eq dv A B' st) fun X r => r.Valid X ∧ ∀ (y : (Ty.table k v).den T) svA ysA svB ysB,
      SlotsDen X M A svA → Holds2 (ETab L k v) ysA svA → SlotsDen X M B' svB → ysB.Perm y.1 →
      Holds2 (ETab L k v) ysB svB → X.den M r.id = .bool (ysA.length == ysB.length && ysA.all (entryIn y)) := by
  simp only [tableEqT]
  refine Made.bind' (sizeT_made hA) fun sA st1 h1 hsA => ?_
  refine Made.bind' (sizeT_made (hB.le h1)) fun sB st2 h2 hsB => ?_
  refine Made.bind' (B.eq_made ((hsA _ h2).1) (hsB _ (TermTable.Le.refl _)).1) fun e1 st3 h3 he1 => ?_
  have l3 := h1.trans (h2.trans h3)
  refine Made.bind' (B.mapL_made (st0 := st3) (P := fun sl X q => q.Valid X ∧ ∀ (y : (Ty.table k v).den T) e svB ysB,
      RelV L k e.1 (X.den M sl.2.1.id) → RelV L v e.2 (X.den M sl.2.2.1.id) → SlotsDen X M B' svB →
      ysB.Perm y.1 → Holds2 (ETab L k v) ysB svB → X.den M q.id = .bool (entryIn y e))
    (TermTable.Le.refl _) A fun sl hsl st' h' => ?_) fun qs st4 h4 hqs => ?_
  · have hk : (sl.2.1 : Tm (L.sort k)).Valid st'.tab := ((hA sl hsl).2.1).le (l3.trans h')
    have hv : (sl.2.2.1 : Tm (L.sort v)).Valid st'.tab := ((hA sl hsl).2.2.1).le (l3.trans h')
    refine Made.bind' (lookupT_made hkeq hc (h0.trans (l3.trans h')) hk (hdv.le (l3.trans h')) (hB.le (l3.trans h'))) fun hv1 st5 h5 hlk => ?_
    obtain ⟨hit, w⟩ := hv1
    dsimp only
    have hlk5 := hlk _ (TermTable.Le.refl _)
    refine Made.bind' (heq st5 sl.2.2.1 w (h0.trans (l3.trans (h'.trans h5))) (hv.le h5) hlk5.2.1) fun e2 st6 h6 he2 => ?_
    refine (B.and_made (hlk5.1.le h6) (he2 _ (TermTable.Le.refl _)).1).mono fun X q hX hq =>
      ⟨hq.1, fun y e svB ysB hek hev hSB hpB hhB => ?_⟩
    have X6 := (Made.le (B.and_made (hlk5.1.le h6) (he2 _ (TermTable.Le.refl _)).1)).trans hX
    obtain ⟨hh1, hh2⟩ := (hlk X (h6.trans X6)).2.2 y e.1 svB ysB hSB hpB hhB hek
    rw [hq.2 M, hh1]
    cases hl : lookupBy (Ty.deq T k) e.1 y.1 with
    | none => simp [Val.toBool, entryIn, hl]
    | some w' =>
      rw [(he2 X X6).2 e.2 w' hev (hh2 w' hl)]
      simp [Val.toBool, entryIn, hl]
  have hqv : QsValid st4.tab qs := forall2_qsValid (fun _ _ h => h.1) (hqs _ (TermTable.Le.refl _))
  have hAl := fun (y : (Ty.table k v).den T) =>
    allSlotT_made (E := ETab (T := T) L k v) (P := entryIn y) (hA.le (l3.trans h4)) hqv
  have hAl0 := allSlotT_made (E := ETab (T := T) L k v) (P := fun _ => true) (hA.le (l3.trans h4)) hqv
  refine Made.bind' (Made.forall hAl0 hAl) fun al st5 h5 hal => ?_
  refine (B.and_made ((he1 _ (h4.trans h5)).1) (hal _ (TermTable.Le.refl _)).1.1).mono fun X r hX hr =>
    ⟨hr.1, fun y svA ysA svB ysB hSA hhA hSB hpB hhB => ?_⟩
  have X5 := (Made.le (B.and_made ((he1 _ (h4.trans h5)).1) (hal _ (TermTable.Le.refl _)).1.1)).trans hX
  have X4 := h5.trans X5
  have X3 := h4.trans X4
  have hal' : AlignedV X M (ETab L k v) (fun e w => w = .bool (entryIn y e)) A qs svA ysA :=
    aligned_forall2 _ (fun sl q e hq _ he => by
      obtain ⟨zk, zv, hw, hzk, hzv⟩ := he
      rcases sl with ⟨f, tk, tv, ⟨⟩⟩
      simp only [SlotItems.dens, List.cons.injEq] at hw
      rw [← hw.1] at hzk
      rw [← hw.2.1] at hzv
      exact hq.2 y e svB ysB hzk hzv hSB hpB hhB) hSA hhA (hqs X X4)
  rw [hr.2 M, (he1 X X3).2 M, (hsA X (h2.trans (h3.trans X3))).2 M svA hSA, (hsB X (h3.trans X3)).2 M svB hSB,
    (((hal X X5).2 y).2 M).2 svA ysA hal', ← holds2_length hhA, ← holds2_length hhB]
  show Val.bool (Val.beq _ _ && _) = _
  simp only [Val.beq, Val.toBool, natCast_beq]

theorem tableEq_ok {X0 : TermTable} {k v : Ty} {kf : EqT (L.sort k)} {f : EqT (L.sort v)} (hkf : EqOk T M L X0 k kf)
    (hc : k.comparable T = true) (hf : EqOk T M L X0 v f) {d n dt : Nat}
    (h1 : collD L T (.table k v) [k, v] = .ok (d, n, dt)) {dv : Tm (L.sort v)} (hdv : dv.Valid X0) :
    EqOk T M L X0 (.table k v) (fun x y => do
      tableEqT kf f dv (← slotsOf (L.dtOf (.table k v)) dt n [L.sort k, L.sort v] x)
        (← slotsOf (L.dtOf (.table k v)) dt n [L.sort k, L.sort v] y)) := by
  intro st sa sb h0 ha hb
  refine Made.bind' (slotsOf_made (n := n) (ss := [L.sort k, L.sort v]) (dt := dt) ha) fun SA st1 h1' hSA => ?_
  refine Made.bind' (slotsOf_made (n := n) (ss := [L.sort k, L.sort v]) (dt := dt) (hb.le h1')) fun SB st2 h2 hSB => ?_
  have l2 := h0.trans (h1'.trans h2)
  refine (tableEqT_made hkf hc hf l2 (hdv.le l2) ((hSA _ h2).1) (hSB _ (TermTable.Le.refl _)).1).mono fun X r hX hr =>
    ⟨hr.1, fun x y hx hy => ?_⟩
  have X2 := (Made.le (tableEqT_made hkf hc hf l2 (hdv.le l2) ((hSA _ h2).1) (hSB _ (TermTable.Le.refl _)).1)).trans hX
  obtain ⟨svA, ysA, eA, hlA, hwA, hpA, hhA⟩ := table_view (M := M) (b := sa) ⟨ha.le (h1'.trans (h2.trans X2)), hx⟩ h1
  obtain ⟨svB, ysB, eB, hlB, hwB, hpB, hhB⟩ := table_view (M := M) (b := sb) ⟨hb.le (h1'.trans (h2.trans X2)), hy⟩ h1
  rw [hr.2 y svA ysA svB ysB ((hSA X (h2.trans X2)).2.2 M svA eA hlA hwA) hhA ((hSB X X2).2.2 M svB eB hlB hwB) hpB hhB]
  show _ = Val.bool (tableBeq (Ty.deq T k) (Ty.deq T v) x.1 y.1)
  simp only [tableBeq, hpA.length_eq, hpB.length_eq, hpA.all_eq]
  congr 2
  refine congrArg _ (funext fun e => ?_)
  obtain ⟨a, b⟩ := e
  simp only [entryIn]
  cases lookupBy (Ty.deq T k) a y.1 <;> rfl


theorem nthT_made {a : Ty} {dv : Tm (L.sort a)} (k : Nat) : {st : Interning} → dv.Valid st.tab → {r : Tm .int} →
    r.Valid st.tab → {S : List (Slot [L.sort a])} → SlotsValid st.tab S →
    Made st (nthT dv k r S st) fun X res => res.Valid X ∧ ∀ sv (ys : List (a.den T)) (c : Nat), SlotsDen X M S sv →
      Holds2 (EBag L a) ys sv → X.den M r.id = .int c → (hc : c ≤ k) → (hk : k < c + ys.length) →
      RelV L a (ys[k - c]'(by omega)) (X.den M res.id)
  | st, hdv, r, hr, [], _ => Made.pure' fun X hX => ⟨hdv.le hX, fun sv ys c hS hh _ hc hk => by
      match sv, hS with
      | [], _ =>
        have : ys = [] := by cases ys <;> simp_all [Holds2, occupied, Forall2]
        subst this; simp at hk; omega⟩
  | st, hdv, r, hr, (f, x, ()) :: S, hS => by
    have hS' := slotsValid_cons.1 hS
    simp only [nthT]
    refine Made.bind' (B.int_made k) fun ik st1 h1 hik => ?_
    refine Made.bind' (B.eq_made (hr.le h1) (hik _ (TermTable.Le.refl _)).1) fun e st2 h2 he => ?_
    refine Made.bind' (B.and_made (hS'.1.1.le (h1.trans h2)) (he _ (TermTable.Le.refl _)).1) fun here st3 h3 hhere => ?_
    have l3 := h1.trans (h2.trans h3)
    refine Made.bind' (oneIf_made (hS'.1.1.le l3)) fun o st4 h4 ho => ?_
    refine Made.bind' (B.add_made (hr.le (l3.trans h4)) (ho _ (TermTable.Le.refl _)).1) fun r' st5 h5 hr' => ?_
    have l5 := l3.trans (h4.trans h5)
    refine Made.bind' (nthT_made k (hdv.le l5) (hr' _ (TermTable.Le.refl _)).1 (hS'.2.le l5)) fun rest st6 h6 hrest => ?_
    have hx : x.Valid st6.tab := hS'.1.2.1.le (l5.trans h6)
    refine (B.ite_made ((hhere _ (h4.trans (h5.trans h6))).1) hx (hrest _ (TermTable.Le.refl _)).1).mono
      fun X res hX hres => ⟨hres.1, fun sv ys c hSd hh hrc hc hk => ?_⟩
    have X6 := (Made.le (B.ite_made ((hhere _ (h4.trans (h5.trans h6))).1) hx
      (hrest _ (TermTable.Le.refl _)).1)).trans hX
    have X5 := h6.trans X6
    have X4 := h5.trans X5
    have X3 := h4.trans X4
    have X2 := h3.trans X3
    have X1 := h2.trans X2
    rw [hres.2 M, (hhere X X3).2 M, (he X X2).2 M, (hik X X1).2 M, hrc]
    match sv, ys, hSd with
    | (false, vs) :: sv, ys, ⟨hf, _, hSd⟩ =>
      have ih := (hrest X X6).2 sv ys c hSd (by simpa [Holds2, occupied] using hh)
        (by rw [(hr' X X5).2 M, hrc, (ho X X4).2 M, hf]; simp [Val.toInt, Val.toBool]) hc hk
      simpa [hf, Val.toBool] using ih
    | (true, vs) :: sv, y :: ys, ⟨hf, hxv, hSd⟩ =>
      simp only [Holds2, occupied, ite_true, List.filterMap_cons, Forall2] at hh
      by_cases hck : c = k
      · subst hck
        obtain ⟨z, rfl, hz⟩ := hh.1
        simp only [SlotItems.dens, List.cons.injEq] at hxv
        have hself : (Val.int (c : Int) == Val.int (c : Int)) = true := by
          show Val.beq _ _ = true; simp [Val.beq]
        simpa [hf, Val.toBool, hxv.1, hself] using hz
      · have ih := (hrest X X6).2 sv ys (c + 1) hSd hh.2
          (by rw [(hr' X X5).2 M, hrc, (ho X X4).2 M, hf]; simp [Val.toInt, Val.toBool]) (by omega)
          (by simp at hk; omega)
        have hne : (Val.int (c : Int) == Val.int (k : Int)) = false := by
          show Val.beq _ _ = false; simp [Val.beq]; omega
        have hi : k - c = (k - (c + 1)) + 1 := by omega
        simp only [hf, hne, Val.toBool, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        simp only [hi, List.getElem_cons_succ]
        exact ih
    | (true, _) :: _, [], _ => simp [Holds2, occupied, Forall2] at hh


theorem list_view {X : TermTable} {t : Ty} {xs : (Ty.list t).den T} {b : Tm (L.sort (.list t))}
    (hb : Rel M L X (.list t) xs b) {d n dt : Nat} (hc : collD L T (.list t) [t] = .ok (d, n, dt)) :
    ∃ sv, X.den M b.id = slotsVal (L.dtOf (.list t)) dt sv ∧ sv.length = n ∧ (∀ p ∈ sv, p.2.length = 1) ∧
      Holds2 (EBag L t) xs sv := by
  rw [Rel] at hb
  obtain ⟨d', n', dt', sv, hc', hl, hv, hw, hh⟩ := (RelWith_list L).1 hb.2
  rw [collD_coll hc] at hc'; cases hc'
  obtain rfl := collD_dtOf hc
  exact ⟨sv, hv, hl, hw, hh⟩

theorem forall2_all {α β : Type} {R : α → β → Prop} {Q : β → Prop} {Q' : α → Prop}
    (h : ∀ a b, R a b → (Q b ↔ Q' a)) : {as : List α} → {bs : List β} → Forall2 R as bs →
    ((∀ b ∈ bs, Q b) ↔ ∀ a ∈ as, Q' a)
  | [], [], _ => by simp
  | a :: as, b :: bs, ⟨hab, hs⟩ => by
    simp only [List.mem_cons, forall_eq_or_imp]
    exact and_congr (h a b hab) (forall2_all h hs)
  | [], _ :: _, hs | _ :: _, [], hs => hs.elim


theorem listEqT_made {X0 : TermTable} {a : Ty} {eq : EqT (L.sort a)} (heq : EqOk T M L X0 a eq) {dv : Tm (L.sort a)}
    {st : Interning} (h0 : X0.Le st.tab) (hdv : dv.Valid st.tab) {A B' : List (Slot [L.sort a])}
    (hA : SlotsValid st.tab A) (hB : SlotsValid st.tab B') :
    Made st (listEqT eq dv A B' st) fun X r => r.Valid X ∧ ∀ svA (x : List (a.den T)) svB (y : List (a.den T)),
      SlotsDen X M A svA → Holds2 (EBag L a) x svA → SlotsDen X M B' svB → Holds2 (EBag L a) y svB →
      X.den M r.id = .bool (listBeq (Ty.deq T a) x y) := by
  simp only [listEqT]
  refine Made.bind' (sizeT_made hA) fun n st1 h1 hn => ?_
  refine Made.bind' (B.int_made 0) fun z st2 h2 hz => ?_
  refine Made.bind' (sizeT_made (hB.le (h1.trans h2))) fun nB st3 h3 hnB => ?_
  refine Made.bind' (B.eq_made ((hn _ (h2.trans h3)).1) (hnB _ (TermTable.Le.refl _)).1) fun e1 st4 h4 he1 => ?_
  have l4 := h1.trans (h2.trans (h3.trans h4))
  refine Made.bind' (B.mapL_made (st0 := st4) (P := fun k X q => q.Valid X ∧ ∀ svA (x : List (a.den T)) svB
      (y : List (a.den T)), SlotsDen X M A svA → Holds2 (EBag L a) x svA → SlotsDen X M B' svB →
      Holds2 (EBag L a) y svB → (hl : x.length = y.length) →
      (X.Holds M q ↔ ∀ hk : k < x.length, Ty.deq T a x[k] (y[k]'(hl ▸ hk)) = true))
    (TermTable.Le.refl _) (List.range A.length) fun k _ st' h' => ?_) fun qs st5 h5 hqs => ?_
  · have l' := l4.trans h'
    refine Made.bind' (B.int_made k) fun ik st6 h6 hik => ?_
    refine Made.bind' (B.lt_made (hik _ (TermTable.Le.refl _)).1 ((hn _ (h2.trans (h3.trans (h4.trans (h'.trans h6))))).1))
      fun lt st7 h7 hlt => ?_
    refine Made.bind' (B.not_made (hlt _ (TermTable.Le.refl _)).1) fun nl st8 h8 hnl => ?_
    have l8 := l'.trans (h6.trans (h7.trans h8))
    refine Made.bind' (nthT_made (T := T) (M := M) k (hdv.le l8) ((hz _ (h3.trans (h4.trans (h'.trans (h6.trans (h7.trans h8)))))).1)
      (hA.le l8)) fun na st9 h9 hna => ?_
    refine Made.bind' (nthT_made (T := T) (M := M) k (hdv.le (l8.trans h9))
      ((hz _ (h3.trans (h4.trans (h'.trans (h6.trans (h7.trans (h8.trans h9))))))).1) (hB.le (l8.trans h9)))
      fun nb st10 h10 hnb => ?_
    refine Made.bind' (heq st10 na nb (h0.trans (l8.trans (h9.trans h10))) ((hna _ h10).1) (hnb _ (TermTable.Le.refl _)).1)
      fun e st11 h11 he => ?_
    refine (B.or_made ((hnl _ (h9.trans (h10.trans h11))).1) (he _ (TermTable.Le.refl _)).1).mono fun X q hX hq =>
      ⟨hq.1, fun svA x svB y hSA hhA hSB hhB hl => ?_⟩
    have X11 := (Made.le (B.or_made ((hnl _ (h9.trans (h10.trans h11))).1) (he _ (TermTable.Le.refl _)).1)).trans hX
    have X10 := h11.trans X11
    have X9 := h10.trans X10
    have X8 := h9.trans X9
    have X7 := h8.trans X8
    have X6 := h7.trans X7
    have Xs := h6.trans X6
    have hnv : X.den M n.id = .int x.length := by
      rw [(hn X (h2.trans (h3.trans (h4.trans (h'.trans Xs))))).2 M svA hSA, ← holds2_length hhA]
    have hzv : X.den M z.id = .int (0 : Nat) := (hz X (h3.trans (h4.trans (h'.trans Xs)))).2 M
    rw [TermTable.Holds, hq.2 M, (hnl X X8).2 M, (hlt X X7).2 M, (hik X X6).2 M, hnv]
    simp only [Val.toInt, Val.toBool, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · rintro (h | h) hk
      · have := of_decide_eq_false h; omega
      · have ea := (hna X X9).2 svA x 0 hSA hhA hzv (Nat.zero_le _) (by omega)
        have eb := (hnb X X10).2 svB y 0 hSB hhB hzv (Nat.zero_le _) (by omega)
        simp only [Nat.sub_zero] at ea eb
        rw [(he X X11).2 _ _ ea eb] at h
        simpa using h
    · intro h
      by_cases hk : k < x.length
      · right
        have ea := (hna X X9).2 svA x 0 hSA hhA hzv (Nat.zero_le _) (by omega)
        have eb := (hnb X X10).2 svB y 0 hSB hhB hzv (Nat.zero_le _) (by omega)
        simp only [Nat.sub_zero] at ea eb
        rw [(he X X11).2 _ _ ea eb]
        simpa using h hk
      · left; exact decide_eq_false (by omega)
  have hqv := forall2_qsValid (fun _ _ h => h.1) (hqs _ (TermTable.Le.refl _))
  refine Made.bind' (B.allT_made fun q hq => hqv q hq) fun al st6 h6 hal => ?_
  refine (B.and_made ((he1 _ (h5.trans h6)).1) (hal _ (TermTable.Le.refl _)).1).mono fun X r hX hr =>
    ⟨hr.1, fun svA x svB y hSA hhA hSB hhB => ?_⟩
  have X6 := (Made.le (B.and_made ((he1 _ (h5.trans h6)).1) (hal _ (TermTable.Le.refl _)).1)).trans hX
  have X5 := h6.trans X6
  have X4 := h5.trans X5
  have X3 := h4.trans X4
  rw [hr.2 M, (he1 X X4).2 M, (hn X (h2.trans (h3.trans X3))).2 M svA hSA, (hnB X X3).2 M svB hSB,
    ← holds2_length hhA, ← holds2_length hhB]
  by_cases hl : x.length = y.length
  · have hb : (Val.int (x.length : Int) == Val.int (y.length : Int)) = true := by
      rw [hl]; show Val.beq _ _ = true; simp [Val.beq]
    rw [hb]
    congr 1
    have hxA : x.length ≤ A.length := by
      rw [slotsDen_length hSA, holds2_length hhA]; exact occupied_length_le svA
    have hall := (forall2_all (Q' := fun k => ∀ hk : k < x.length, Ty.deq T a x[k] (y[k]'(hl ▸ hk)) = true)
      (fun k q h => (h.2 svA x svB y hSA hhA hSB hhB hl)) (hqs X X5))
    rw [Val.toBool, Bool.true_and, Bool.eq_iff_iff, listBeq_iff]
    change X.Holds M al ↔ _
    rw [((hal X X6).2 M), hall]
    constructor
    · intro h; exact ⟨hl, fun k hk => h k (List.mem_range.2 (by omega)) hk⟩
    · rintro ⟨_, h⟩ k _ hk; exact h k hk
  · have hb : listBeq (Ty.deq T a) x y = false := by
      rw [Bool.eq_false_iff]; intro h; exact hl (listBeq_iff.1 h).1
    rw [hb]
    have : (Val.int (x.length : Int) == Val.int (y.length : Int)) = false := by
      show Val.beq _ _ = false; simp [Val.beq]; omega
    simp [this, Val.toBool]


theorem listEq_ok {X0 : TermTable} {a : Ty} {f : EqT (L.sort a)} (heq : EqOk T M L X0 a f) {d n dt : Nat}
    (h1 : collD L T (.list a) [a] = .ok (d, n, dt)) {dv : Tm (L.sort a)} (hdv : dv.Valid X0) :
    EqOk T M L X0 (.list a) (fun x y => do
      listEqT f dv (← slotsOf (L.dtOf (.list a)) dt n [L.sort a] x) (← slotsOf (L.dtOf (.list a)) dt n [L.sort a] y)) := by
  intro st sa sb h0 ha hb
  refine Made.bind' (slotsOf_made (n := n) (ss := [L.sort a]) (dt := dt) ha) fun SA st1 h1' hSA => ?_
  refine Made.bind' (slotsOf_made (n := n) (ss := [L.sort a]) (dt := dt) (hb.le h1')) fun SB st2 h2 hSB => ?_
  have l2 := h0.trans (h1'.trans h2)
  refine (listEqT_made heq l2 (hdv.le l2) ((hSA _ h2).1) (hSB _ (TermTable.Le.refl _)).1).mono fun X r hX hr =>
    ⟨hr.1, fun x y hx hy => ?_⟩
  have X2 := (Made.le (listEqT_made heq l2 (hdv.le l2) ((hSA _ h2).1) (hSB _ (TermTable.Le.refl _)).1)).trans hX
  obtain ⟨svA, eA, hlA, hwA, hhA⟩ := list_view (M := M) (b := sa) ⟨ha.le (h1'.trans (h2.trans X2)), hx⟩ h1
  obtain ⟨svB, eB, hlB, hwB, hhB⟩ := list_view (M := M) (b := sb) ⟨hb.le (h1'.trans (h2.trans X2)), hy⟩ h1
  exact hr.2 svA x svB y ((hSA X (h2.trans X2)).2.2 M svA eA hlA hwA) hhA ((hSB X X2).2.2 M svB eB hlB hwB) hhB


theorem EqFns.build_made : {ts : List Ty} → {f : (t : Ty) → t ∈ ts → EncM (EqT (L.sort t))} → {st : Interning} →
    (∀ t (ht : t ∈ ts) st', MadeOk st' ((f t ht).run st') fun X g => t.comparable T = true ∧ EqOk T M L X t g) →
    MadeOk st ((EqFns.build ts f).run st) fun X fs => (∀ t ∈ ts, t.comparable T = true) ∧ EqsOk T M L X ts fs
  | [], _, _, _ => MadeOk.pure fun _ _ => ⟨fun _ h => (nomatch h), trivial⟩
  | u :: ts, f, st, hf => by
    simp only [EqFns.build]
    refine MadeOk.bind (hf u List.mem_cons_self st) fun g st1 h1 hg => ?_
    refine MadeOk.bind (EqFns.build_made fun t ht st' => hf t (List.mem_cons_of_mem _ ht) st') fun gs st2 h2 hgs =>
      MadeOk.pure fun X hX => ?_
    obtain ⟨hc, he⟩ := hg X (h2.trans hX)
    obtain ⟨hcs, hes⟩ := hgs X hX
    refine ⟨fun t ht => ?_, he, hes⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hc
    · exact hcs t ht

theorem EqFnss.build_made : {vs : List (Alt Ty)} → {f : (a : Alt Ty) → a ∈ vs → EncM (EqFns L a.tys)} →
    {st : Interning} → (∀ a (ha : a ∈ vs) st', MadeOk st' ((f a ha).run st') fun X g =>
      (∀ t ∈ a.tys, t.comparable T = true) ∧ EqsOk T M L X a.tys g) →
    MadeOk st ((EqFnss.build vs f).run st) fun X fss =>
      (∀ a ∈ vs, ∀ t ∈ a.tys, t.comparable T = true) ∧ EqssOk T M L X vs fss
  | [], _, _, _ => MadeOk.pure fun _ _ => ⟨fun _ h => (nomatch h), trivial⟩
  | b :: vs, f, st, hf => by
    simp only [EqFnss.build]
    refine MadeOk.bind (hf b List.mem_cons_self st) fun g st1 h1 hg => ?_
    refine MadeOk.bind (EqFnss.build_made fun a ha st' => hf a (List.mem_cons_of_mem _ ha) st') fun gs st2 h2 hgs =>
      MadeOk.pure fun X hX => ?_
    obtain ⟨hc, he⟩ := hg X (h2.trans hX)
    obtain ⟨hcs, hes⟩ := hgs X hX
    refine ⟨fun a ha => ?_, he, hes⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hc
    · exact hcs a ha


theorem eqFn_made : (t : Ty) → (st : Interning) →
    MadeOk st ((eqFn L T t).run st) fun X f => t.comparable T = true ∧ EqOk T M L X t f
  | .int, st | .str, st | .point _, st | .id, st | .span, st | .bool, st => by
    rw [eqFn]; exact MadeOk.pure fun _ _ => ⟨rfl, eqOk_eq (by simp)⟩
  | .dsl k a, st => by
    rw [eqFn]
    split
    · rename_i hk; simp only [beq_iff_eq] at hk; subst hk
      exact MadeOk.pure fun _ _ => ⟨rfl, eqOk_eq (by simp)⟩
    · exact MadeOk.throw
  | .fn .., st | .param _, st => by rw [eqFn]; exact MadeOk.throw
  | .tuple ts, st => by
    rw [eqFn]
    split
    · rename_i he
      have he' : (Ty.tuple ts).eqable T = true := by rw [Ty.eqable_tuple]; exact he
      exact MadeOk.pure fun _ _ => ⟨eqable_comparable _ he', eqOk_eq he'⟩
    · refine MadeOk.bind (MadeOk.ofExcept (P := fun _ _ => True) fun _ _ _ _ => trivial) fun F st1 _ _ => ?_
      refine MadeOk.bind (EqFns.build_made fun u hu st' => eqFn_made u st') fun fs st2 _ hfs =>
        MadeOk.pure fun X hX => ?_
      obtain ⟨hc, hes⟩ := hfs X hX
      refine ⟨by rw [Ty.comparable_tuple, Ty.comparables_iff]; exact hc, fun st' a b h0 ha hb => ?_⟩
      refine (fieldsEqT_made F.d 0 ts hes 0 h0 (Tm.Valid.cast _ ha) (Tm.Valid.cast _ hb)).mono
        fun X' r _ h => ⟨h.1, fun x y hx hy => ?_⟩
      obtain ⟨d1, n1, va, hf1, ea, hx⟩ := (RelWith_tuple L).1 hx
      obtain ⟨d2, n2, vb, hf2, eb, hy⟩ := (RelWith_tuple L).1 hy
      obtain rfl := find_det F.h hf1
      obtain rfl := find_det F.h hf2
      exact h.2 x y [] [] va vb (by simpa using ea) (by simpa using eb) rfl rfl hx hy
  | .adt i a, st => by
    rw [eqFn]
    split
    · rename_i he; exact MadeOk.pure fun _ _ => ⟨eqable_comparable _ he, eqOk_eq he⟩
    · refine MadeOk.bind (MadeOk.ofExcept (P := fun _ _ => True) fun _ _ _ _ => trivial) fun F st1 _ _ => ?_
      refine MadeOk.bind (EqFnss.build_made fun v hv st' =>
        EqFns.build_made fun u hu st'' => eqFn_made u st'') fun fss st2 _ hfss => MadeOk.pure fun X hX => ?_
      obtain ⟨hc, hes⟩ := hfss X hX
      refine ⟨Ty.comparable_adt_iff.2 hc, fun st' ta tb h0 ha hb => ?_⟩
      refine (altsEqT_made F.d 0 _ hes h0 (Tm.Valid.cast _ ha) (Tm.Valid.cast _ hb)).mono
        fun X' r _ h => ⟨h.1, fun x y hx hy => ?_⟩
      obtain ⟨d1, n1, hf1, hx⟩ := (RelWith_adt L).1 hx
      obtain ⟨d2, n2, hf2, hy⟩ := (RelWith_adt L).1 hy
      obtain rfl := find_det F.h hf1
      obtain rfl := find_det F.h hf2
      show _ = Val.bool ((Ty.semWith (Dsl.val T) T (.adt i a)).2 x y)
      rw [Adt.beq_toAlts]
      exact h.2.2 _ _ (by simpa [RelAlts] using hx) (by simpa [RelAlts] using hy)
  | .bag a, st => by
    rw [eqFn]
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ p => collD L T (.bag a) [a] = .ok p) fun _ h _ _ => h)
      fun p st1 _ hp => ?_
    obtain ⟨d, n, dt⟩ := p
    dsimp only
    refine MadeOk.bind (eqFn_made a st1) fun f st2 h2 hf => MadeOk.pure fun X hX => ?_
    obtain ⟨hc, he⟩ := hf X hX
    exact ⟨by rw [Ty.comparable_bag]; exact hc, bagEq_ok he (hp _ (h2.trans hX))⟩
  | .table k v, st => by
    rw [eqFn]
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ p => collD L T (.table k v) [k, v] = .ok p) fun _ h _ _ => h)
      fun p st1 _ hp => ?_
    obtain ⟨d, n, dt⟩ := p
    dsimp only
    refine MadeOk.bind (MadeOk.needO (defaultS_made v st1)) fun dv st2 h2 hdv => ?_
    refine MadeOk.bind (eqFn_made k st2) fun kf st3 h3 hkf => ?_
    refine MadeOk.bind (eqFn_made v st3) fun f st4 h4 hf => MadeOk.pure fun X hX => ?_
    obtain ⟨hck, hek⟩ := hkf X (h4.trans hX)
    obtain ⟨hcv, hev⟩ := hf X hX
    exact ⟨by simp only [Ty.comparable_table, hck, hcv, Bool.and_self],
      tableEq_ok hek hck hev (hp _ (h2.trans (h3.trans (h4.trans hX)))) (hdv _ (h3.trans (h4.trans hX)))⟩
  | .list a, st => by
    rw [eqFn]
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ p => collD L T (.list a) [a] = .ok p) fun _ h _ _ => h)
      fun p st1 _ hp => ?_
    obtain ⟨d, n, dt⟩ := p
    dsimp only
    refine MadeOk.bind (MadeOk.needO (defaultS_made a st1)) fun dv st2 h2 hdv => ?_
    refine MadeOk.bind (eqFn_made a st2) fun f st3 h3 hf => MadeOk.pure fun X hX => ?_
    obtain ⟨hc, he⟩ := hf X hX
    exact ⟨by rw [Ty.comparable_list]; exact hc, listEq_ok he (hp _ (h2.trans (h3.trans hX))) (hdv _ (h3.trans hX))⟩
termination_by t => t.size T


theorem eqCode_made {t : Ty} {sx sy : Code L t} {st : Interning} (hvx : Code.Valid st.tab t sx)
    (hvy : Code.Valid st.tab t sy) :
    MadeOk st ((eqCode L T t sx sy).run st) fun X r => r.Valid X ∧ ∀ x y, Rel M L X t x sx → Rel M L X t y sy →
      X.den M r.id = .bool (Ty.deq T t x y) := by
  simp only [eqCode]
  refine MadeOk.bind (eqFn_made (M := M) t st) fun f st1 h1 hf => ?_
  refine MadeOk.bind (MadeOk.ofExcept (P := fun _ tx => Code.sorted? t sx = some tx) fun _ h _ _ => need_ok.1 h)
    fun tx st2 h2 htx => ?_
  refine MadeOk.bind (MadeOk.ofExcept (P := fun _ ty => Code.sorted? t sy = some ty) fun _ h _ _ => need_ok.1 h)
    fun ty st3 h3 hty => ?_
  have htx' := htx _ h3
  have hty' := hty _ (TermTable.Le.refl _)
  have hX := (hf _ (h2.trans h3)).2
  refine MadeOk.ofB ((hX st3 tx ty (TermTable.Le.refl _) ((hvx.sorted htx').le (h1.trans (h2.trans h3)))
    ((hvy.sorted hty').le (h1.trans (h2.trans h3)))).mono fun X r _ h => ⟨h.1, fun x y hx hy => ?_⟩)
  exact h.2 x y ((rel_sorted? htx' x).1 hx).2 ((rel_sorted? hty' y).1 hy).2

theorem lookupCode_made {k w : Ty} {t : Tm (L.sort (.table k w))} {kt : Tm (L.sort k)} {st : Interning}
    (ht : t.Valid st.tab) (hkt : kt.Valid st.tab) :
    MadeOk st ((lookupCode L T k w t kt).run st) fun X r => r.1.Valid X ∧ r.2.Valid X ∧
      ∀ (x : (Ty.table k w).den T) key, Rel M L X (.table k w) x t → RelV L k key (X.den M kt.id) →
        X.den M r.1.id = .bool (lookupBy (Ty.deq T k) key x.1).isSome ∧
        ∀ val, lookupBy (Ty.deq T k) key x.1 = some val → RelV L w val (X.den M r.2.id) := by
  simp only [lookupCode]
  refine MadeOk.bind (MadeOk.ofExcept (P := fun _ p => collD L T (.table k w) [k, w] = .ok p) fun _ h _ _ => h)
    fun p st1 h1 hp => ?_
  obtain ⟨d, n, dt⟩ := p
  dsimp only
  refine MadeOk.bind (eqFn_made (M := M) k st1) fun eq st2 h2 heq => ?_
  refine MadeOk.bind (MadeOk.needO (defaultS_made w st2)) fun dv st3 h3 hdv => ?_
  have l3 := h1.trans (h2.trans h3)
  refine MadeOk.bind (MadeOk.ofB (slotsOf_made (n := n) (dt := dt) (ss := [L.sort k, L.sort w]) (ht.le l3)))
    fun S st4 h4 hS => ?_
  have heq4 := heq _ (h3.trans h4)
  refine MadeOk.ofB ((lookupT_made heq4.2 heq4.1 (TermTable.Le.refl _) (hkt.le (l3.trans h4))
    ((hdv _ h4).le (TermTable.Le.refl _)) (hS _ (TermTable.Le.refl _)).1).mono fun X r hX h =>
      ⟨h.1, h.2.1, fun x key hx hk => ?_⟩)
  have X4 := (Made.le (lookupT_made heq4.2 heq4.1 (TermTable.Le.refl _) (hkt.le (l3.trans h4))
    ((hdv _ h4).le (TermTable.Le.refl _)) (hS _ (TermTable.Le.refl _)).1)).trans hX
  obtain ⟨sv, ys, e, hl, hw, hperm, hh⟩ := table_view hx (hp _ (h2.trans (h3.trans (h4.trans X4))))
  exact h.2.2 x key sv ys ((hS X X4).2.2 M sv e hl hw) hperm hh hk


theorem encodeBin_made {a b c : Ty} (op : BinOp T a b c) {sx : Code L a} {sy : Code L b} {st : Interning}
    (hvx : Code.Valid st.tab a sx) (hvy : Code.Valid st.tab b sy) :
    MadeOk st ((encodeBin L op sx sy).run st) fun X r => Code.Valid X c r ∧ ∀ x y, Rel M L X a x sx →
      Rel M L X b y sy → Rel M L X c (op.eval x y) r := by
  cases op with
  | add =>
    have hx := hvx sx rfl
    have hy := hvy sy rfl
    refine MadeOk.ofB ((B.add_made hx hy).mono fun X r _ h => ⟨fun _ e => Option.some.inj e ▸ h.1, fun x y hx' hy' => ?_⟩)
    rw [Rel] at hx' hy' ⊢
    refine ⟨h.1, (RelWith_int L).2 ?_⟩
    rw [h.2 M, (RelWith_int L).1 hx'.2, (RelWith_int L).1 hy'.2]
    rfl
  | sub =>
    have hx := hvx sx rfl
    have hy := hvy sy rfl
    refine MadeOk.ofB ((B.sub_made hx hy).mono fun X r _ h => ⟨fun _ e => Option.some.inj e ▸ h.1, fun x y hx' hy' => ?_⟩)
    rw [Rel] at hx' hy' ⊢
    refine ⟨h.1, (RelWith_int L).2 ?_⟩
    rw [h.2 M, (RelWith_int L).1 hx'.2, (RelWith_int L).1 hy'.2]
    rfl
  | mul =>
    have hx := hvx sx rfl
    have hy := hvy sy rfl
    refine MadeOk.ofB ((B.mul_made hx hy).mono fun X r _ h => ⟨fun _ e => Option.some.inj e ▸ h.1, fun x y hx' hy' => ?_⟩)
    rw [Rel] at hx' hy' ⊢
    refine ⟨h.1, (RelWith_int L).2 ?_⟩
    rw [h.2 M, (RelWith_int L).1 hx'.2, (RelWith_int L).1 hy'.2]
    rfl
  | div =>
    have hx := hvx sx rfl
    have hy := hvy sy rfl
    refine MadeOk.ofB ((tdivT_made hx hy).mono fun X r _ h => ⟨fun _ e => Option.some.inj e ▸ h.1, fun x y hx' hy' => ?_⟩)
    rw [Rel] at hx' hy' ⊢
    refine ⟨h.1, (RelWith_int L).2 ?_⟩
    rw [h.2 M x y ((RelWith_int L).1 hx'.2) ((RelWith_int L).1 hy'.2)]
    rfl
  | mod =>
    have hx := hvx sx rfl
    have hy := hvy sy rfl
    refine MadeOk.ofB ((tmodT_made hx hy).mono fun X r _ h => ⟨fun _ e => Option.some.inj e ▸ h.1, fun x y hx' hy' => ?_⟩)
    rw [Rel] at hx' hy' ⊢
    refine ⟨h.1, (RelWith_int L).2 ?_⟩
    rw [h.2 M x y ((RelWith_int L).1 hx'.2) ((RelWith_int L).1 hy'.2)]
    rfl
  | lt =>
    have hx := hvx sx rfl
    have hy := hvy sy rfl
    refine MadeOk.ofB ((B.lt_made hx hy).mono fun X r _ h => ⟨fun _ e => Option.some.inj e ▸ h.1, fun x y hx' hy' => ?_⟩)
    rw [Rel] at hx' hy'
    refine (rel_bool _ _).2 ⟨h.1, ?_⟩
    rw [h.2 M, (RelWith_int L).1 hx'.2, (RelWith_int L).1 hy'.2]
    rfl
  | le =>
    have hx := hvx sx rfl
    have hy := hvy sy rfl
    refine MadeOk.ofB ((B.le_made hx hy).mono fun X r _ h => ⟨fun _ e => Option.some.inj e ▸ h.1, fun x y hx' hy' => ?_⟩)
    rw [Rel] at hx' hy'
    refine (rel_bool _ _).2 ⟨h.1, ?_⟩
    rw [h.2 M, (RelWith_int L).1 hx'.2, (RelWith_int L).1 hy'.2]
    rfl
  | gt =>
    have hx := hvx sx rfl
    have hy := hvy sy rfl
    refine MadeOk.ofB ((B.lt_made hy hx).mono fun X r _ h => ⟨fun _ e => Option.some.inj e ▸ h.1, fun x y hx' hy' => ?_⟩)
    rw [Rel] at hx' hy'
    refine (rel_bool _ _).2 ⟨h.1, ?_⟩
    rw [h.2 M, (RelWith_int L).1 hx'.2, (RelWith_int L).1 hy'.2]
    rfl
  | ge =>
    have hx := hvx sx rfl
    have hy := hvy sy rfl
    refine MadeOk.ofB ((B.le_made hy hx).mono fun X r _ h => ⟨fun _ e => Option.some.inj e ▸ h.1, fun x y hx' hy' => ?_⟩)
    rw [Rel] at hx' hy'
    refine (rel_bool _ _).2 ⟨h.1, ?_⟩
    rw [h.2 M, (RelWith_int L).1 hx'.2, (RelWith_int L).1 hy'.2]
    rfl
  | and =>
    have hx := hvx sx rfl
    have hy := hvy sy rfl
    refine MadeOk.ofB ((B.and_made hx hy).mono fun X r _ h => ⟨fun _ e => Option.some.inj e ▸ h.1, fun x y hx' hy' => ?_⟩)
    rw [Rel] at hx' hy' ⊢
    refine ⟨h.1, (RelWith_bool L).2 ?_⟩
    rw [h.2 M, (RelWith_bool L).1 hx'.2, (RelWith_bool L).1 hy'.2]
    rfl
  | or =>
    have hx := hvx sx rfl
    have hy := hvy sy rfl
    refine MadeOk.ofB ((B.or_made hx hy).mono fun X r _ h => ⟨fun _ e => Option.some.inj e ▸ h.1, fun x y hx' hy' => ?_⟩)
    rw [Rel] at hx' hy' ⊢
    refine ⟨h.1, (RelWith_bool L).2 ?_⟩
    rw [h.2 M, (RelWith_bool L).1 hx'.2, (RelWith_bool L).1 hy'.2]
    rfl
  | concat =>
    have hx := hvx sx rfl
    have hy := hvy sy rfl
    refine MadeOk.ofB ((B.cat_made hx hy).mono fun X r _ h => ⟨fun _ e => Option.some.inj e ▸ h.1, fun x y hx' hy' => ?_⟩)
    rw [Rel] at hx' hy' ⊢
    refine ⟨h.1, (RelWith_str L).2 ?_⟩
    rw [h.2 M, (RelWith_str L).1 hx'.2, (RelWith_str L).1 hy'.2]
    rfl
  | eq hc =>
    simp only [encodeBin]
    refine (eqCode_made (M := M) hvx hvy).mono fun X r _ h => ⟨fun _ e => Option.some.inj e ▸ h.1, fun x y hx hy => ?_⟩
    refine (rel_bool _ _).2 ⟨h.1, ?_⟩
    rw [h.2 x y hx hy, BinOp.eval_eq hc, toBool_ofBool]
  | ne hc =>
    simp only [encodeBin]
    refine MadeOk.bind (eqCode_made (M := M) hvx hvy) fun e st1 h1 he => ?_
    refine MadeOk.ofB ((B.not_made (he _ (TermTable.Le.refl _)).1).mono fun X r hX h =>
      ⟨fun _ e => Option.some.inj e ▸ h.1, fun x y hx hy => ?_⟩)
    have X1 := (Made.le (B.not_made (he _ (TermTable.Le.refl _)).1)).trans hX
    refine (rel_bool _ _).2 ⟨h.1, ?_⟩
    rw [h.2 M, (he X X1).2 x y hx hy, BinOp.eval_ne hc, toBool_ofBool]
    rfl


theorem items_terms {X : TermTable} {t : Ty} {w : EncodeGap} : {xs : List (t.den T)} → {items : List (Code L t)} →
    {ts : List (Tm (L.sort t))} →
    Forall2 (Rel M L X t) xs items → Forall2 (fun x y => need w (Code.sorted? t x) = .ok y) items ts →
    Forall2 (fun x tm => RelV L t x (X.den M tm.id)) xs ts
  | [], [], [], _, _ => trivial
  | y :: _, _ :: _, _ :: _, ⟨h1, h2⟩, ⟨h3, h4⟩ =>
    ⟨((rel_sorted? (need_ok.1 h3) y).1 h1).2, items_terms h2 h4⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ | _, [], _ :: _, _, h | _, _ :: _, [], _, h => nomatch h

theorem items_den {X : TermTable} {s : SmtSort} {tr : Tm .bool} (htr : X.den M tr.id = .bool true) :
    (ts : List (Tm s)) → SlotsDen X M (ts.map ((tr, ·, ())) : List (Slot [s])) (ts.map fun tm => (true, [X.den M tm.id]))
  | [] => trivial
  | _ :: ts => ⟨htr, rfl, items_den htr ts⟩

theorem items_ebag {X : TermTable} {t : Ty} : {xs : List (t.den T)} → {ts : List (Tm (L.sort t))} →
    Forall2 (fun x tm => RelV L t x (X.den M tm.id)) xs ts →
    Forall2 (EBag L t) xs (ts.map fun tm => [X.den M tm.id])
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hs⟩ => ⟨⟨_, rfl, h⟩, items_ebag hs⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem listOf_made {t : Ty} {items : List (Tm (L.sort t))} {st : Interning} (hi : ∀ x ∈ items, x.Valid st.tab) :
    MadeOk st ((listOf L T t items).run st) fun X rc => rc.1.Valid X ∧ rc.2.Valid X ∧ (∀ xs : List (t.den T),
      Forall2 (fun x tm => RelV L t x (X.den M tm.id)) xs items → X.Holds M rc.2 → Rel M L X (.list t) xs rc.1) ∧
      (X.Holds M rc.2 ↔ items.length ≤ L.count (.list t)) := by
  simp only [listOf]
  refine MadeOk.bind (MadeOk.ofExcept (P := fun _ p => collD L T (.list t) [t] = .ok p) fun _ h _ _ => h)
    fun p st1 h1 hp => ?_
  obtain ⟨d, n, dt⟩ := p
  dsimp only
  refine MadeOk.bind (MadeOk.needO (defaultS_made t st1)) fun dflt st2 h2 hd => ?_
  split
  · rename_i hle
    refine MadeOk.bind (MadeOk.ofB (B.lit_made true)) fun tr st3 h3 htr => ?_
    refine MadeOk.bind (MadeOk.ofB (B.lit_made false)) fun ff st4 h4 hff => ?_
    have l4 := h1.trans (h2.trans (h3.trans h4))
    have hS : SlotsValid st4.tab ((items.map ((tr, ·, ())) : List (Slot [L.sort t])) ++
        List.replicate (n - items.length) (ff, dflt, ())) := by
      refine slotsValid_append.2 ⟨fun sl hsl => ?_, slotsValid_replicate ⟨(hff _ (TermTable.Le.refl _)).1,
        by simp only [SlotItems.Valid]; exact ⟨(hd _ (h3.trans h4)), trivial⟩⟩ _⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hsl
      exact ⟨(htr _ h4).1, by simp only [SlotItems.Valid]; exact ⟨(hi x hx).le l4, trivial⟩⟩
    refine MadeOk.bind (MadeOk.ofB (slotsTerm_made (d := L.dtOf (.list t)) (dt := dt) hS)) fun r st5 h5 hr => ?_
    refine MadeOk.bind (MadeOk.ofB tt_made) fun c st6 h6 hc => MadeOk.pure fun X hX => ?_
    have X5 := h6.trans hX
    have hn : L.count (.list t) = n := collD_count (hp _ (h2.trans (h3.trans (h4.trans (h5.trans X5)))))
    refine ⟨(hr X X5).1, (hc X hX).1, fun xs hx _ => ?_, ⟨fun _ => hn ▸ hle, fun _ => holds_of_true (hc X hX).2 M⟩⟩
    let sv := items.map (fun tm => (true, [X.den M tm.id])) ++ List.replicate (n - items.length) (false, [X.den M dflt.id])
    have hSd : SlotsDen X M ((items.map ((tr, ·, ())) : List (Slot [L.sort t])) ++
        List.replicate (n - items.length) (ff, dflt, ())) sv :=
      slotsDen_append (items_den ((htr X (h4.trans (h5.trans X5))).2 M) items)
        (empty_den (ss := [L.sort t]) (fun M => (hff X (h5.trans X5)).2 M) (dflt, ()) (n - items.length))
    show Tm.Valid X r ∧ RelV L (.list t) xs (X.den M r.id)
    refine ⟨(hr X X5).1, (RelWith_list L).2 ⟨d, n, dt, sv, collD_coll (hp _ (h2.trans (h3.trans (h4.trans (h5.trans X5))))),
      by simp [sv]; omega, ?_, ?_, ?_⟩⟩
    · rw [(hr X X5).2 M sv hSd, collD_dtOf (hp _ (h2.trans (h3.trans (h4.trans (h5.trans X5)))))]
    · intro p hp
      simp only [sv, List.mem_append, List.mem_map, List.mem_replicate] at hp
      rcases hp with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    · show Forall2 _ xs (occupied sv)
      rw [show occupied sv = items.map fun tm => [X.den M tm.id] by
        simp [sv, occupied, List.filterMap_append, List.filterMap_map, Function.comp_def]]
      exact items_ebag hx
  · refine MadeOk.bind (MadeOk.ofB (slotsTerm_made (d := L.dtOf (.list t)) (dt := dt) (ss := [L.sort t])
      slotsValid_nil)) fun r st3 h3 hr => ?_
    refine MadeOk.bind (MadeOk.ofB (B.lit_made false)) fun c st4 h4 hc => MadeOk.pure fun X hX => ?_
    have hn : L.count (.list t) = n := collD_count (hp _ (h2.trans (h3.trans (h4.trans hX))))
    have hf : ¬ X.Holds M c := by simp [TermTable.Holds, (hc X hX).2 M, Val.toBool]
    refine ⟨(hr X (h4.trans hX)).1, (hc X hX).1, fun xs _ hh => absurd hh hf, ⟨fun hh => absurd hh hf, fun h => ?_⟩⟩
    omega


end
end Tazuna.Smt
