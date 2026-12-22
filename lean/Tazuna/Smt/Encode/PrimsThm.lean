import Tazuna.Smt.Encode.PrimCode

/-! What a built-in's code claims (`PrimOk`), and what the shapes the codes are made of claim. -/

namespace Tazuna.Smt

open Tazuna.Ir BuildE G
variable {T : TypeTable} {M : SolverModel} {L : Layout} {t : TermTable}

/-- What a run answers at `a`: where its condition holds its code stands for `y`, and, where the arguments fit as `φs`
say, the condition holds exactly where the call fits. -/
def Answers (M : SolverModel) (L : Layout) {r : Ty} (u : TermTable) (ps : List Ty) (a : Ty.dens T ps) (cs : (codeds L ps).Code)
    (y : r.den T) (φ : Fittings T ps → Prop) (X : TermTable) {u' : TermTable} (o : CondIn L r u') : Prop :=
  (X.Holds M o.2.tm → Rel M L X r y o.1.val) ∧ ∀ φs, FRels M L u ps a φs cs → (X.Holds M o.2.tm ↔ φ φs)

/-- A function's code stands for it, and exactly where it fits, where each run answers. -/
theorem rel_closed {ps : List Ty} {r : Ty} (hr : r.isFn = false) {f : (Ty.fn ps r).den T} {φ : Fitting T (.fn ps r)}
    {run : {u : TermTable} → CodesIn L ps u → BuildE u (CondIn L r)}
    (h : ∀ {u} (xs : CodesIn L ps u) (a : Ty.dens T ps), Rels M L u ps a xs.val →
      KeepsOk (run xs) fun X o => Answers M L u ps a xs.val (f a) (fun φs => (φ a φs).1) X o) {X : TermTable} :
    Rel M L X (.fn ps r) f (closed run (t := t)).val ∧ FRel M L X (.fn ps r) f φ (closed run (t := t)).val :=
  ⟨⟨trivial, fun _ _ xs Y hY o e a ha hc => (h xs a ha Y hY o e).1 hc⟩,
    ⟨trivial, fun _ _ xs Y hY o e a φs ha hφ => ⟨(h xs a ha Y hY o e).2 φs hφ, fun _ => frel_of_notFn hr _ _ _⟩⟩⟩

theorem always_keeps {r : Ty} {x : Build t (CodeIn L r)} {y : r.den T} (hx : x.Keeps fun X c => Rel M L X r y c.val) :
    KeepsOk (always x) fun X o => X.Holds M o.2.tm ∧ Rel M L X r y o.1.val :=
  .ofG (.bind hx fun _ _ hc => .bind (lit_keeps true) fun h _ ht X hX =>
    ⟨congrArg Val.toBool (ht X hX M), hc X (by le_chain)⟩)

theorem one_keeps {r : Ty} {x : Build t (TmIn · (L.sort r))} {h : r.termCoded = true} {y : r.den T}
    (hx : x.Keeps fun X v => RelV L r y (X.den M v.id)) :
    KeepsOk (one x h) fun X o => X.Holds M o.2.tm ∧ Rel M L X r y o.1.val :=
  always_keeps (.bind hx fun _ _ hv X hX => (rel_ofTerm (h := h) hX).2 (hv X hX))

/-- A condition that always holds answers a call that always fits. -/
theorem Answers.always {r : Ty} {u X u' : TermTable} {ps : List Ty} {a : Ty.dens T ps} {cs : (codeds L ps).Code} {y : r.den T}
    {φ : Fittings T ps → Prop} (hφ : ∀ φs, φ φs) {o : CondIn L r u'} (h : X.Holds M o.2.tm ∧ Rel M L X r y o.1.val) :
    Answers M L u ps a cs y φ X o := ⟨fun _ => h.2, fun φs _ => ⟨fun _ => hφ φs, fun _ => h.1⟩⟩

theorem CodeIn.app_keeps {ps : List Ty} {r : Ty} {f : CodeIn L (.fn ps r) t} {g : (Ty.fn ps r).den T}
    (hf : Rel M L t (.fn ps r) g f.val) (xs : CodesIn L ps t) (a : Ty.dens T ps) (ha : Rels M L t ps a xs.val) :
    KeepsOk (f.app xs) fun X o => (X.Holds M o.2.tm → Rel M L X r (g a) o.1.val) ∧
      ∀ φ φs, FRel M L t (.fn ps r) g φ f.val → FRels M L t ps a φs xs.val →
        (X.Holds M o.2.tm ↔ (φ a φs).1) ∧ (X.Holds M o.2.tm → FRel M L X r (g a) (φ a φs).2 o.1.val) :=
  fun X hX o e => ⟨hf.2 t (.refl t) xs X hX o e a ha, fun _ φs hφ hs => hφ.2 t (.refl t) xs X hX o e a φs ha hs⟩

theorem termOf_keeps {F : TermTable → Type} {a : Ty} {c : CodeIn L a t} {k : TmIn t (L.sort a) → BuildE t F}
    {Q : {u : TermTable} → TermTable → F u → Prop}
    (hk : ∀ x, a.termCoded = true → (∀ X, t.Le X → ∀ v : a.den T, Rel M L X a v c.val → RelV L a v (X.den M x.id)) → KeepsOk (k x) Q) :
    KeepsOk (termOf c k) Q :=
  .needs fun h => hk _ h fun _ hX v hv => (rel_term h v hX).1 hv

theorem variant_keeps {a : Ty} {k : Nat} {fs : ArgsIn t} {hs : L.sort a = .dt (L.dtOf a)} :
    KeepsOk (variant T a k fs hs) fun X x => ∃ F : Found L a, X.den M x.id = .ctor F.d k (X.dens M fs.val) :=
  .look fun F _ => .ofG (.bind (ctor_keeps F.d k fs) fun _ _ hx X hX => ⟨F, hx X hX M⟩)

/-- What a slot's result answers for its items. -/
def SlotAnswer (M : SolverModel) (L : Layout) (X : TermTable) {ps : List Ty} {r : Ty} {ss : List SmtSort} (g : (Ty.fn ps r).den T)
    (Φ : Fitting T (.fn ps r) → Prop) (sl : Slot ss) (rc : Tm (L.sort r) × Tm .bool) : Prop :=
  ∀ y, RelVs L ps y (sl.2.dens X M) → (X.Holds M rc.2 → RelV L r (g y) (X.den M rc.1.id)) ∧
    ∀ φ, Φ φ → ∀ φs, (X.Holds M rc.2 ↔ (φ y φs).1)

theorem slotTerms_keeps {ps : List Ty} {r : Ty} {ss : List SmtSort} {g : (Ty.fn ps r).den T} (hss : ps.map L.sort = ss) :
    {t : TermTable} → {f : CodeIn L (.fn ps r) t} → Rel M L t (.fn ps r) g f.val → (S : List (Slot ss)) → (hS : SlotsValid t S) →
    KeepsOk (slotTerms hss f S hS) fun X R => Forall2 (SlotAnswer M L X g fun φ => FRel M L t (.fn ps r) g φ f.val) S R.val
  | _, _, _, [], _ => fun _ _ _ e => by cases e; trivial
  | t, f, hf, sl :: S, hS => by
    have hS' := AllIn.cons_iff.1 hS
    refine .needs fun hp => .bind (P := fun X o => ∀ y, RelVs L ps y (sl.2.dens X M) → (X.Holds M o.2.tm → Rel M L X r (g y) o.1.val) ∧
      ∀ φ, FRel M L t (.fn ps r) g φ f.val → ∀ φs, (X.Holds M o.2.tm ↔ (φ y φs).1)) ?_ fun h1 v hv => termOf_keeps (T := T) (M := M) fun x _ hx =>
      .bind (slotTerms_keeps hss (Rel.le h1 hf) S _) fun h2 R hR X hX _ e => ?_
    · intro X hX o e y hy
      have hs : Rels M L t ps y (CodesIn.ofItems ps hp ⟨sl.2.cast hss.symm, SlotItems.Valid.cast _ hS'.1.2⟩).val :=
        rels_ofItems (.refl t) (by
          show RelVs L ps y ((sl.2.cast hss.symm).dens t M)
          rw [SlotItems.dens_cast, ← SlotItems.dens_le ((Build.le _).trans hX) M hS'.1.2]; exact hy)
      have h := CodeIn.app_keeps hf _ y hs X hX o e
      exact ⟨h.1, fun φ hφ φs => (h.2 φ φs hφ (frels_of_notFn (fun a ha => Ty.notFn_of_termCoded (hp a ha)) _ _ _)).1⟩
    · cases e
      refine ⟨fun y hy => ⟨fun hc => hx X (by le_chain) _ ((hv X (by le_chain) y hy).1 hc), (hv X (by le_chain) y hy).2⟩, ?_⟩
      exact forall2_imp (fun _ _ h y hy => ⟨(h y hy).1, fun φ hφ => (h y hy).2 φ (hφ.le h1)⟩) (hR X hX)

/-- The occupied slots of `S` hold the items `xs`, in some order; each slot's items are `w` in number. -/
def SlotsAt {α : Type} {ss : List SmtSort} (M : SolverModel) (X : TermTable) (E : α → List Val → Prop) (w : Nat) (S : List (Slot ss))
    (xs : List α) : Prop :=
  ∃ sv ys, SlotsDen X M S sv ∧ (∀ p ∈ sv, p.2.length = w) ∧ ys.Perm xs ∧ Holds2 E ys sv

/-- `v` is a collection of `c` whose occupied slots hold `xs`. -/
def CollAt {α : Type} (T : TypeTable) (L : Layout) (E : α → List Val → Prop) (c : Ty) (item : List Ty) (v : Val) (xs : List α) : Prop :=
  ∃ d n dt sv ys, collD L T c item = .ok (d, n, dt) ∧ v = slotsVal (L.dtOf c) dt sv ∧ sv.length = n ∧
    (∀ p ∈ sv, p.2.length = item.length) ∧ ys.Perm xs ∧ Holds2 E ys sv

theorem CollAt.bag {a : Ty} {v : Val} {xs : (Ty.bag a).den T} (h : CollAt T L (EBag L a) (.bag a) [a] v xs) : RelV L (.bag a) xs v :=
  let ⟨d, n, dt, sv, ys, hc, e, hl, hw, hp, hh⟩ := h
  (RelWith_bag L).2 ⟨d, n, dt, sv, collD_coll hc, hl, collD_dtOf hc ▸ e, hw, ys, hp, hh⟩

theorem CollAt.table {k w : Ty} {v : Val} {x : (Ty.table k w).den T} (h : CollAt T L (ETab L k w) (.table k w) [k, w] v x.1) :
    RelV L (.table k w) x v :=
  let ⟨d, n, dt, sv, ys, hc, e, hl, hw, hp, hh⟩ := h
  (RelWith_table L).2 ⟨d, n, dt, sv, collD_coll hc, hl, collD_dtOf hc ▸ e, hw, ys, hp, hh⟩

theorem onBag_keeps {F : TermTable → Type} {a : Ty} {b : TmIn t (L.sort (.bag a))} {xs : (Ty.bag a).den T}
    (hb : RelV L (.bag a) xs (t.den M b.id)) {k : {u : TermTable} → t.Le u → Nat → SlotsIn u [L.sort a] → BuildE u F}
    {Q : {u : TermTable} → TermTable → F u → Prop}
    (hk : ∀ {u} (h : t.Le u) d dt (S : SlotsIn u [L.sort a]), collD L T (.bag a) [a] = .ok (d, S.val.length, dt) →
      (∀ X, u.Le X → SlotsAt M X (EBag L a) 1 S.val xs) → KeepsOk (k h dt S) Q) : KeepsOk (onBag T a b k) Q :=
  .look fun (d, n, dt) hc => Build.Keeps.bind (slotsOf_keeps _) fun h S hS => by
    obtain rfl := (hS _ (.refl _)).1
    refine hk h d dt S hc fun X hX => ?_
    obtain ⟨sv, ys, e, hl, hw, hp, hh⟩ := bag_val hb hc
    exact ⟨sv, ys, (hS X hX).2 M sv ((b.den_at (by le_chain) M).trans e) hl hw, hw, hp, hh⟩

theorem onTable_keeps {F : TermTable → Type} {k w : Ty} {b : TmIn t (L.sort (.table k w))} {x : (Ty.table k w).den T}
    (hb : RelV L (.table k w) x (t.den M b.id)) {g : {u : TermTable} → t.Le u → Nat → SlotsIn u [L.sort k, L.sort w] → BuildE u F}
    {Q : {u : TermTable} → TermTable → F u → Prop}
    (hk : ∀ {u} (h : t.Le u) d dt (S : SlotsIn u [L.sort k, L.sort w]), collD L T (.table k w) [k, w] = .ok (d, S.val.length, dt) →
      (∀ X, u.Le X → SlotsAt M X (ETab L k w) 2 S.val x.1) → KeepsOk (g h dt S) Q) : KeepsOk (onTable T k w b g) Q :=
  .look fun (d, n, dt) hc => Build.Keeps.bind (slotsOf_keeps _) fun h S hS => by
    obtain rfl := (hS _ (.refl _)).1
    refine hk h d dt S hc fun X hX => ?_
    obtain ⟨sv, ys, e, hl, hw, hp, hh⟩ := table_val hb hc
    exact ⟨sv, ys, (hS X hX).2 M sv ((b.den_at (by le_chain) M).trans e) hl hw, hw, hp, hh⟩

section
variable {ps : List Ty} {r : Ty} {ss : List SmtSort} {hss : ps.map L.sort = ss} {f : CodeIn L (.fn ps r) t} {S : SlotsIn t ss}
  {g : (Ty.fn ps r).den T} {α : Type} {E : α → List Val → Prop} {w : Nat} {xs : List α}

/-- The slots' results with their guards: aligned with the items where the guards hold, which is where each item fits. -/
theorem slotTerms_at (toD : α → Ty.dens T ps) (toF : Fittings T ps) (hE : ∀ y vs, E y vs → RelVs L ps (toD y) vs)
    (hf : Rel M L t (.fn ps r) g f.val) (hS : ∀ X, t.Le X → SlotsAt M X E w S.val xs) :
    KeepsOk (slotTerms hss f S.val S.valid) fun X R => ∃ sv ys, SlotsDen X M S.val sv ∧ (∀ p ∈ sv, p.2.length = w) ∧
      ys.Perm xs ∧ Holds2 E ys sv ∧
      (GuardsHold X M S.val (R.val.map (·.2)) → AlignedV X M E (fun y v => RelV L r (g (toD y)) v) S.val (R.val.map (·.1)) sv ys) ∧
      ∀ φ, FRel M L t (.fn ps r) g φ f.val → (GuardsHold X M S.val (R.val.map (·.2)) ↔ allFit xs fun x => (φ (toD x) toF).1) :=
  fun X hX R e => by
    have hR := slotTerms_keeps hss hf S.val S.valid X hX R e
    obtain ⟨sv, ys, hSd, hw, hp, hh⟩ := hS X ((Build.le _).trans hX)
    refine ⟨sv, ys, hSd, hw, hp, hh, fun hg => aligned_of _ (fun _ _ y h _ he hc => (h (toD y) (hE y _ he)).1 hc) hSd hh hR hg,
      fun φ hφ => ?_⟩
    exact (guards_exact (P := fun y => (φ (toD y) toF).1) _ (fun _ _ y h _ he => (h (toD y) (hE y _ he)).2 φ hφ toF) hSd hh hR).trans
      (allFit_perm hp)

theorem overSlots_keeps {o : Ty} {use : {u : TermTable} → SlotsIn u ss → TmsIn (L.sort r) u → Build u (TmIn · (L.sort o))}
    {ho : o.termCoded = true} (toD : α → Ty.dens T ps) (toF : Fittings T ps) (hE : ∀ y vs, E y vs → RelVs L ps (toD y) vs)
    (hf : Rel M L t (.fn ps r) g f.val) (hS : ∀ X, t.Le X → SlotsAt M X E w S.val xs) {out : o.den T}
    (huse : ∀ {u} (h : t.Le u) (qs : TmsIn (L.sort r) u), (use (S.lift h) qs).Keeps fun X x => ∀ sv ys, (∀ p ∈ sv, p.2.length = w) →
      ys.Perm xs → AlignedV X M E (fun y v => RelV L r (g (toD y)) v) S.val qs.val sv ys → RelV L o out (X.den M x.id)) :
    KeepsOk (overSlots hss f S use ho) fun X c => (X.Holds M c.2.tm → Rel M L X o out c.1.val) ∧
      ∀ φ, FRel M L t (.fn ps r) g φ f.val → (X.Holds M c.2.tm ↔ allFit xs fun x => (φ (toD x) toF).1) :=
  .bind (slotTerms_at toD toF hE hf hS) fun h1 R hR => .ofG (.bind (huse h1 _) fun h2 x hx => .bind (allSlotT_holds _ _)
    fun h3 c hc X hX => by
      obtain ⟨sv, ys, _, hw, hp, _, ha, hex⟩ := hR X (by le_chain)
      have hc := hc X hX M
      exact ⟨fun h => (rel_ofTerm (h := ho) hX).2 (hx X (by le_chain) sv ys hw hp (ha (hc.1 h))), fun φ hφ => hc.trans (hex φ hφ)⟩)

theorem mapOver_keeps {β : Type} {E' : β → List Val → Prop} {c : Ty} {item : List Ty}
    {N : SlotItems ss → Tm (L.sort r) → SlotItems (item.map L.sort)} {hN : ∀ {u xs q}, xs.Valid u → q.Valid u → (N xs q).Valid u}
    {hs : L.sort c = .dt (L.dtOf c)} {hc : c.termCoded = true} (toD : α → Ty.dens T ps) (toF : Fittings T ps)
    (hE : ∀ y vs, E y vs → RelVs L ps (toD y) vs) (hf : Rel M L t (.fn ps r) g f.val)
    (hS : ∀ X, t.Le X → SlotsAt M X E w S.val xs) (to : α → β)
    (hto : ∀ X y (xs : SlotItems ss) q, E y (xs.dens X M) → RelV L r (g (toD y)) (X.den M q.id) → E' (to y) ((N xs q).dens X M))
    {out : c.den T} (hout : ∀ v, CollAt T L E' c item v (xs.map to) → RelV L c out v) :
    KeepsOk (mapOver T hss f S c item N hN hs hc) fun X o => (X.Holds M o.2.tm → Rel M L X c out o.1.val) ∧
      ∀ φ, FRel M L t (.fn ps r) g φ f.val →
        (X.Holds M o.2.tm ↔ allFit xs (fun x => (φ (toD x) toF).1) ∧ xs.length ≤ L.count c) :=
  .bind (slotTerms_at toD toF hE hf hS) fun h1 R hR => .bind (collOf_keeps E' _) fun h2 x hx => .ofG (.bind (allSlotT_holds _ _)
    fun h3 c1 hc1 => .bind (andT_holds _ _) fun h4 c2 hc2 X hX => by
      obtain ⟨sv, ys, hSd, hw, hp, hh, ha, hex⟩ := hR X (by le_chain)
      have hx := hx X (by le_chain)
      have hc2 := (hc2 X hX M).trans (and_congr (hc1 X (by le_chain) M) Iff.rfl)
      have key := fun hg => mapSlots_den to N (hto X) (ha hg)
      refine ⟨fun h => ?_, fun φ hφ => hc2.trans ((and_congr_right fun hg => ?_).trans (and_congr (hex φ hφ) Iff.rfl))⟩
      · obtain ⟨hg, hf⟩ := hc2.1 h
        obtain ⟨sv', h1', _, h3', h4'⟩ := key hg
        obtain ⟨d, n, dt, sv2, ys2, r1, r2, r3, r4, r5, r6⟩ := hx.1 sv' _ h1' (by simpa using h3') h4' hf
        exact (rel_ofTerm (h := hc) hX).2 (hout _ ⟨d, n, dt, sv2, ys2, r1, r2, r3, r4, r5.trans (hp.map to), r6⟩)
      · obtain ⟨sv', h1', _, h3', h4'⟩ := key hg
        refine (hx.2 sv' h1' (by simpa using h3')).trans ?_
        rw [← holds2_length h4', List.length_map, hp.length_eq])
end

theorem viewOver_keeps {α β : Type} {E : α → List Val → Prop} {E' : β → List Val → Prop} {w : Nat} {xs : List α} {ss : List SmtSort}
    {S : SlotsIn t ss} {c : Ty} {item : List Ty}
    {N : SlotItems ss → SlotItems (item.map L.sort)} {hN : ∀ {u xs}, xs.Valid u → (N xs).Valid u}
    {hs : L.sort c = .dt (L.dtOf c)} {hc : c.termCoded = true}
    (hS : ∀ X, t.Le X → SlotsAt M X E w S.val xs) (to : α → β)
    (hto : ∀ X y (xs : SlotItems ss), E y (xs.dens X M) → E' (to y) ((N xs).dens X M))
    {out : c.den T} (hout : ∀ v, CollAt T L E' c item v (xs.map to) → RelV L c out v) :
    KeepsOk (viewOver T S c item N hN hs hc) fun X o => (X.Holds M o.2.tm → Rel M L X c out o.1.val) ∧
      (X.Holds M o.2.tm ↔ xs.length ≤ L.count c) :=
  .bind (.ofG (lit_keeps true)) fun h1 tr _ => .bind (collOf_keeps E' _) fun h2 x hx X hX _ e => by
    cases e
    obtain ⟨sv, ys, hSd, hw, hp, hh⟩ := hS X (by le_chain)
    have hx := hx X hX
    obtain ⟨sv', h1', _, h3', h4'⟩ := mapSlots_den to (fun xs (_ : Tm .bool) => N xs) (fun y xs _ h _ => hto X y xs h)
      (aligned_map (V := fun _ _ => True) (fun _ => tr.tm) (fun _ _ _ => trivial) hSd hh)
    refine ⟨fun h => ?_, (hx.2 sv' h1' (by simpa using h3')).trans (by rw [← holds2_length h4', List.length_map, hp.length_eq])⟩
    obtain ⟨d, n, dt, sv2, ys2, r1, r2, r3, r4, r5, r6⟩ := hx.1 sv' _ h1' (by simpa using h3') h4' h
    exact (rel_ofTerm (h := hc) hX).2 (hout _ ⟨d, n, dt, sv2, ys2, r1, r2, r3, r4, r5.trans (hp.map to), r6⟩)

/-- What the term of an argument's code stands for in every later table. -/
theorem Rel.term {a : Ty} {v : a.den T} {c : CodeIn L a t} (h : Rel M L t a v c.val) (ha : a.termCoded = true := by rfl)
    {X : TermTable} (hX : t.Le X) : RelV L a v (X.den M (c.term ha).id) := (rel_term ha v hX).1 (h.le hX)

/-- As `Rel.term`, in the code's own table. -/
theorem Rel.here {a : Ty} {v : a.den T} {c : CodeIn L a t} (h : Rel M L t a v c.val) (ha : a.termCoded = true := by rfl) :
    RelV L a v (t.den M (c.term ha).id) := h.term ha (.refl t)

section
variable {X : TermTable}
theorem Rel.int {v : Ty.int.den T} {c : CodeIn L .int t} (h : Rel M L t .int v c.val) (hX : t.Le X) :
    X.den M (c.term rfl).id = .int v := (RelWith_int L).1 (h.term rfl hX)
theorem Rel.str {v : Ty.str.den T} {c : CodeIn L .str t} (h : Rel M L t .str v c.val) (hX : t.Le X) :
    X.den M (c.term rfl).id = .str v := (RelWith_str L).1 (h.term rfl hX)
theorem Rel.span {v : Ty.span.den T} {c : CodeIn L .span t} (h : Rel M L t .span v c.val) (hX : t.Le X) :
    X.den M (c.term rfl).id = .int v := (RelWith_span L).1 (h.term rfl hX)
theorem Rel.point {k} {v : (Ty.point k).den T} {c : CodeIn L (.point k) t} (h : Rel M L t (.point k) v c.val) (hX : t.Le X) :
    X.den M (c.term rfl).id = .int v := (RelWith_point L).1 (h.term rfl hX)
theorem Rel.bool {v : Ty.bool.den T} {c : CodeIn L .bool t} (h : Rel M L t .bool v c.val) (hX : t.Le X) :
    X.den M (c.term rfl).id = .bool (Ty.toBool v) := (relV_bool _ _).1 (h.term rfl hX)
end

/-- A built-in that builds one term and always fits. -/
theorem rel_one {ps : List Ty} {r : Ty} {hr : r.termCoded = true} {f : (Ty.fn ps r).den T} {φ : Fitting T (.fn ps r)}
    (hφ : ∀ a φs, (φ a φs).1) {run : {u : TermTable} → CodesIn L ps u → BuildE u (CondIn L r)}
    (h : ∀ {u} (xs : CodesIn L ps u) (a : Ty.dens T ps), Rels M L u ps a xs.val →
      KeepsOk (run xs) fun X o => X.Holds M o.2.tm ∧ Rel M L X r (f a) o.1.val) {X : TermTable} :
    Rel M L X (.fn ps r) f (closed run (t := t)).val ∧ FRel M L X (.fn ps r) f φ (closed run (t := t)).val :=
  rel_closed (Ty.notFn_of_termCoded hr) (fun xs a ha => (h xs a ha).mono fun _ _ _ h => .always (hφ a) h)

/-- What a build of two terms means where they are known. -/
theorem at_keeps {s s1 s2 : SmtSort} {x : Build t (TmIn · s)} {a : TmIn t s1} {b : TmIn t s2} {v w : Val} (op : Val → Val → Val)
    (hx : x.Keeps fun X c => ∀ M, X.den M c.id = op (X.den M a.id) (X.den M b.id)) (ha : ∀ X, t.Le X → X.den M a.id = v)
    (hb : ∀ X, t.Le X → X.den M b.id = w) : x.Keeps fun X c => X.den M c.id = op v w :=
  fun X hX => by
    refine (hx X hX M).trans ?_
    rw [ha X (x.le.trans hX), hb X (x.le.trans hX)]

/-- A built-in's code stands for it, exactly where the call fits. -/
def PrimOk (T : TypeTable) (M : SolverModel) (L : Layout) (p : Prim) : Prop :=
  ∀ (pl : PrimAt p) (args : List Ty) (hp : p.ok T args = true) {t : TermTable} {s : CodeIn L (p.ty.inst args) t},
    primCode L p pl.lit args hp = .ok s → ∀ {X : TermTable},
      Rel M L X (p.ty.inst args) (p.den T pl args hp) s.val ∧ FRel M L X (p.ty.inst args) (p.den T pl args hp) (p.fits L.count args hp) s.val

/-- Slots aligned with a predicate's results, read as the predicate. -/
theorem aligned_pred {α : Type} {ss : List SmtSort} {X : TermTable} {E : α → List Val → Prop} {p : α → Ty.bool.den T} {S : List (Slot ss)}
    {qs : List (Tm .bool)} {sv : List (Bool × List Val)} {ys : List α} (h : AlignedV X M E (fun y v => RelV L .bool (p y) v) S qs sv ys) :
    Aligned X M E (fun y => Ty.toBool (p y)) S qs sv ys := alignedV_mono (fun _ v h => (relV_bool _ v).1 h) h

theorem alignedV_length {α : Type} {ss : List SmtSort} {s : SmtSort} {X : TermTable} {E : α → List Val → Prop} {V : α → Val → Prop} :
    {S : List (Slot ss)} → {qs : List (Tm s)} → {sv : List (Bool × List Val)} → {ys : List α} → AlignedV X M E V S qs sv ys → S.length = sv.length
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, (false, _) :: _, _, ⟨_, _, h⟩ | _ :: _, _ :: _, (true, _) :: _, _ :: _, ⟨_, _, _, _, h⟩ => congrArg (· + 1) (alignedV_length h)

/-- What the kept slots hold: the items `P` keeps, at the collection's own size. -/
theorem keptT_keeps {ss : List SmtSort} {d dt : Nat} {S : SlotsIn t ss} {qs : TmsIn .bool t} :
    (keptT d dt S qs).Keeps fun X r => ∀ {α : Type} {E : α → List Val → Prop} {P : α → Bool} sv ys, Aligned X M E P S.val qs.val sv ys →
      ∃ sv', X.den M r.id = slotsVal d dt sv' ∧ sv'.length = S.val.length ∧ Holds2 E (ys.filter P) sv' ∧ sv'.map (·.2) = sv.map (·.2) :=
  .bind (filterSlots_keeps _ _ _ _) fun h1 S' hS' => (slotsTerm_keeps _).mono fun X hX hr α E P sv ys hA => by
    obtain ⟨sv', h1', h2', h3'⟩ := (hS' X ((Build.le _).trans hX)).2 M sv ys hA
    refine ⟨sv', hr M sv' h1', ?_, h2', h3'⟩
    have hl : sv'.length = sv.length := by simpa using congrArg List.length h3'
    exact hl.trans (alignedV_length hA).symm

theorem map_snd_widths {sv sv' : List (Bool × List Val)} (h : sv'.map (·.2) = sv.map (·.2)) {w : Nat} (hw : ∀ p ∈ sv, p.2.length = w) :
    ∀ p ∈ sv', p.2.length = w := fun p hp => by
  obtain ⟨q, hq, e⟩ := List.mem_map.1 (h ▸ List.mem_map_of_mem hp : p.2 ∈ sv.map (·.2))
  exact e ▸ hw q hq

/-- What a function's code answers at one term. -/
theorem CodeIn.item_keeps {a r : Ty} (ha : a.termCoded = true) {f : CodeIn L (.fn [a] r) t} {g : (Ty.fn [a] r).den T}
    (hf : Rel M L t (.fn [a] r) g f.val) (x : TmIn t (L.sort a)) :
    KeepsOk (f.app (.cons (.ofTerm ha x) .nil)) fun X o => ∀ v : a.den T, RelV L a v (X.den M x.id) →
      (X.Holds M o.2.tm → Rel M L X r (g (v, ())) o.1.val) ∧
      ∀ φ, FRel M L t (.fn [a] r) g φ f.val → (X.Holds M o.2.tm ↔ (φ (v, ()) (Fitting.dflt _, ())).1) := by
  intro X hX o eo v hv
  have hs : Rels M L t [a] (v, ()) (CodesIn.cons (.ofTerm ha x) .nil).val :=
    ⟨(rel_ofTerm (h := ha) (.refl _)).2 (by rw [TmIn.den_at x ((Build.le _).trans hX) M] at hv; exact hv), trivial⟩
  have h := CodeIn.app_keeps hf _ (v, ()) hs X hX o eo
  exact ⟨h.1, fun φ hφ => (h.2 φ (Fitting.dflt _, ()) hφ ⟨frel_of_notFn (Ty.notFn_of_termCoded ha) _ _ _, trivial⟩).1⟩

/-- A choice between two results, each with its condition: the second always answers. -/
theorem choose_keeps {r : Ty} {hr : r.termCoded = true} {c : TmIn t .bool} {v : CondIn L r t} {err : TmIn t (L.sort r)} (b : Bool) :
    (chooseT c v err hr).Keeps fun X o =>
      X.den M c.id = .bool b → (X.Holds M o.2.tm ↔ if b then X.Holds M v.2.tm else True) ∧
        ∀ y : r.den T, RelV L r y (if b then X.den M (v.1.term hr).id else X.den M err.id) → Rel M L X r y o.1.val :=
  .bind (ite_keeps _ _ _) fun h1 x hx => .bind (lit_keeps true) fun h2 tr htr => .bind (ite_keeps _ _ _) fun h3 g hg X hX hc => by
    have hg := hg X hX M
    have hx := hx X (h2.trans (h3.trans hX)) M
    simp only [TmIn.lift_id, hc, Val.toBool] at hg hx
    refine ⟨?_, fun y hy => (rel_ofTerm (h := hr) hX).2 ?_⟩
    · cases b
      · simp only [Bool.false_eq_true, ite_false] at hg ⊢
        exact iff_true_intro (congrArg Val.toBool (hg.trans (htr X (h3.trans hX) M)))
      · simp only [ite_true] at hg ⊢
        exact iff_of_eq (congrArg (fun v => Val.toBool v = true) hg)
    · rw [TmIn.lift_id, hx]; exact hy

/-- A built-in whose code is there without a term of its own, and always fits. -/
theorem rel_known {ps : List Ty} {r : Ty} (hr : r.isFn = false) {f : (Ty.fn ps r).den T} {φ : Fitting T (.fn ps r)} (hφ : ∀ a φs, (φ a φs).1)
    {k : {u : TermTable} → CodesIn L ps u → CodeIn L r u}
    (h : ∀ {u} (xs : CodesIn L ps u) (a : Ty.dens T ps), Rels M L u ps a xs.val → Rel M L u r (f a) (k xs).val) {X : TermTable} :
    Rel M L X (.fn ps r) f (closed (fun xs => always (.pure (k xs))) (t := t)).val ∧
      FRel M L X (.fn ps r) f φ (closed (fun xs => always (.pure (k xs))) (t := t)).val :=
  rel_closed hr fun xs a ha => .mono (always_keeps fun _ hX => (h xs a ha).le hX) fun _ _ _ h => .always (hφ a) h

end Tazuna.Smt
