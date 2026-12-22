import Tazuna.Smt.Encode.Rels

/-! What a pattern's code claims. -/

namespace Tazuna.Smt

open Tazuna.Ir GrownE
variable {T : TypeTable} {M : SolverModel} {L : Layout}

theorem selItems_keeps {d k : Nat} : {t : TermTable} → (x : TmIn t (.dt d)) → (ts : List Ty) → (j : Nat) →
    (selItems (L := L) d k x ts j).Keeps fun X r =>
      ∀ M, r.items.dens X M = (List.range' j ts.length).map fun i => M.sel d k i (X.den M x.id)
  | _, _, [], _ => fun _ _ _ => rfl
  | _, x, a :: ts, j => by
    rw [selItems]
    refine .bind (G.sel_keeps x) fun h1 a ha => .bind (selItems_keeps (x.lift h1) ts (j + 1)) fun h2 r hr X hX M => ?_
    show X.den M a.id :: r.items.dens X M = _
    rw [ha X (h2.trans hX) M, hr X hX M]
    simp [List.range'_succ]

theorem dens_selItems {ts : List Ty} {d k : Nat} {t : TermTable} {x : TmIn t (.dt d)} {X : TermTable} {r : SlotItems (ts.map L.sort)}
    (hr : ∀ M, r.dens X M = (List.range' 0 ts.length).map fun i => M.sel d k i (X.den M x.id))
    {vals : List Val} (hx : X.den M x.id = .ctor d k vals) (hl : ts.length = vals.length) : r.dens X M = vals :=
  selItems_ctor (x := x.tm) hr hx hl

/-- What the match of a value on a pattern claims of the match's code. -/
def Matches (M : SolverModel) (L : Layout) (X : TermTable) {Δ : List Ty} (δ : Option (Ty.dens T Δ)) {u : TermTable}
    (r : TmIn u .bool × CodesIn L Δ u) : Prop :=
  (X.Holds M r.1.tm ↔ δ.isSome) ∧ ∀ d, δ = some d → Rels M L X Δ d r.2.val

theorem holds_of_den {X : TermTable} {c : Tm .bool} {b : Bool} (h : X.den M c.id = .bool b) : X.Holds M c ↔ b = true := by
  rw [TermTable.Holds, h]; rfl

theorem str_keeps {t : TermTable} (s : Str) : (G.str (t := t) s).Keeps fun X c => ∀ M, X.den M c.id = .str s :=
  fun X hX M => by rw [TmIn.den_at _ hX, Grown.val_den]; exact G.node_den M

mutual
theorem encodePat_keeps {a : Ty} {Δ : List Ty} : (p : Pat T a Δ) → {t : TermTable} → (s : CodeIn L a t) →
    KeepsOk (encodePat L p s) fun X r => (∀ x, Rel M L t a x s.val → Matches M L X (p.match x) r) ∧
      (a.isFn = false → ∀ u ∈ Δ, u.isFn = false) ∧ ∀ x φ, FRel M L t a x φ s.val → ∀ δ, p.match x = some δ →
        FRels M L X Δ δ (p.fts φ) r.2.val
  | .wild, _, _ => by
    simp only [encodePat]
    exact .ofG (.bind (G.lit_keeps true) fun _ c hc X hX =>
      ⟨fun _ _ => ⟨iff_of_true ((holds_of_den (hc X hX M)).2 rfl) rfl, fun _ _ => trivial⟩, by simp, fun _ _ _ _ _ => trivial⟩)
  | .bind, _, s => by
    simp only [encodePat]
    refine .ofG (.bind (G.lit_keeps true) fun h c hc X hX => ⟨fun x hx => ⟨iff_of_true ((holds_of_den (hc X hX M)).2 rfl) rfl, fun δ hδ => ?_⟩,
      fun h u hu => by simp at hu; exact hu ▸ h, fun _ _ hf δ hδ => ?_⟩) <;> cases hδ
    · exact ⟨hx.le (h.trans hX), trivial⟩
    · exact ⟨hf.le (h.trans hX), trivial⟩
  | .int n, _, s => by
    simp only [encodePat]
    refine .ofG (.bind (G.int_keeps n) fun h1 i hi => .bind (G.eq_keeps _ _) fun h2 e he X hX =>
      ⟨fun x hx => ⟨?_, fun _ _ => trivial⟩, by simp, fun _ _ _ _ _ => trivial⟩)
    have hv := (RelWith_int L).1 (hx.le (h1.trans (h2.trans hX))).2
    refine (holds_of_den (he X hX M)).trans ?_
    simp only [TmIn.lift_id]
    rw [hv, hi X (h2.trans hX) M]
    show Val.beq (.int x) (.int n) = true ↔ (Pat.match (T := T) (.int n) x).isSome
    simp only [Pat.match]
    cases hb : (@BEq.beq Int _ x n) <;> simp [Val.beq, hb]
    rfl
  | .str lit, _, s => by
    simp only [encodePat]
    refine .ofG (.bind (str_keeps lit) fun h1 i hi => .bind (G.eq_keeps _ _) fun h2 e he X hX =>
      ⟨fun x hx => ⟨?_, fun _ _ => trivial⟩, by simp, fun _ _ _ _ _ => trivial⟩)
    have hv := (RelWith_str L).1 (hx.le (h1.trans (h2.trans hX))).2
    refine (holds_of_den (he X hX M)).trans ?_
    simp only [TmIn.lift_id]
    rw [hv, hi X (h2.trans hX) M]
    obtain ⟨x, hxd⟩ := x
    obtain ⟨lit, hl⟩ := lit
    simp only [Pat.match]
    show Val.beq (.str ⟨x, hxd⟩) (.str ⟨lit, hl⟩) = true ↔ _
    by_cases hb : x = lit
    · subst hb; simp [Val.beq]; rfl
    · have : (@BEq.beq Str _ ⟨x, hxd⟩ ⟨lit, hl⟩) = false := by simp [hb]
      simp [Val.beq, hb, this]
  | .bool b, _, s => by
    simp only [encodePat]
    have hv := fun (x : Ty.bool.den T) X (hX : Rel M L X .bool x s.val) => (RelWith_bool L).1 hX.2
    cases b
    · refine .ofG (.bind (G.not_keeps _) fun h e he X hX =>
        ⟨fun x hx => ⟨(holds_of_den (he X hX M)).trans ?_, fun _ _ => trivial⟩, by simp, fun _ _ _ _ _ => trivial⟩)
      erw [hv x X (hx.le (h.trans hX))]
      cases x <;> simp [Pat.match, Ty.toBool, Val.toBool, Option.isSome]
    · refine .ofG (fun X hX => ⟨fun x hx => ⟨(holds_of_den (hv x X (hx.le hX))).trans ?_, fun _ _ => trivial⟩, by simp,
        fun _ _ _ _ _ => trivial⟩)
      cases x <;> simp [Pat.match, Ty.toBool, Option.isSome]
  | @Pat.tuple _ ts _ ps, t, s => by
    simp only [encodePat]
    refine .look fun F hF => .bind (.ofG (selItems_keeps _ ts 0)) fun h1 xs hxs => .needs fun hc => ?_
    have hnf := fun a ha => Ty.notFn_of_termCoded (hc a ha)
    refine (encodePats_keeps ps _).mono fun X hX r h => ⟨fun x hx => h.1 x ?_, fun _ => h.2 hnf,
      fun _ _ _ δ _ => frels_of_notFn (h.2 hnf) δ _ _⟩
    obtain ⟨d, n, vals, hf, e, hv⟩ := (RelWith_tuple L).1 (hx.le h1).2
    obtain ⟨d', n', hF'⟩ := F
    obtain ⟨rfl, rfl⟩ : d = d' ∧ n = n' := by simpa using hf.symm.trans hF'
    refine rels_ofItems (.refl _) ?_
    rw [dens_selItems (hxs _ (.refl _)) e (relVs_length _ _ hv).symm]
    exact hv
  | @Pat.ctor _ i args _ v ps, t, s => by
    simp only [encodePat]
    refine .look fun F hF => .bind (.ofG (selItems_keeps _ _ 0)) fun h1 xs hxs => .needs fun hc => ?_
    have hnf := fun a ha => Ty.notFn_of_termCoded (hc a ha)
    refine .bind (encodePats_keeps ps _) fun h2 r hr => .ofG (.bind (G.is_keeps _) fun h3 c hcv =>
      .bind (G.andT_holds _ _) fun h4 m hm X hX => ?_)
    have hnf := (hr _ (.refl _)).2 hnf
    refine ⟨fun x hx => ?_, fun _ => hnf, fun _ _ _ δ _ => frels_of_notFn hnf δ _ _⟩
    have hX2 := h2.trans (h3.trans (h4.trans hX))
    obtain ⟨hm0, hfields⟩ := adtView_den v F s.val x (hx.le (h1.trans hX2)).2
    have hcv := holds_of_den (c := c.tm) (hcv X (h4.trans hX) M)
    erw [hm0] at hcv
    have hm := hm X hX M
    simp only [Pat.match]
    cases hp : Alts.proj (Adt.toAlts x) v with
    | none => exact ⟨hm.trans (by rw [show X.Holds M c.tm ↔ _ from hcv, hp]; simp), fun _ hδ => by simp at hδ⟩
    | some y =>
      obtain ⟨vals, e, hv⟩ := hfields y hp
      obtain ⟨h1', h2'⟩ := (hr X (h3.trans (h4.trans hX))).1 y (rels_ofItems (.refl _) (by
        rw [dens_selItems (hxs _ (.refl _)) (by
          exact (TermTable.den_le hX2 M ((TmIn.mk s.val.id s.valid).lift h1).valid.1).symm.trans e) (relVs_length _ _ hv).symm]
        exact hv))
      exact ⟨hm.trans ((and_congr hcv h1').trans (by simp [hp])), fun δ' hδ => h2' δ' (by simpa using hδ)⟩
  | .as p, _, s => by
    simp only [encodePat]
    refine .bind (encodePat_keeps p s) fun h r hr X hX _ e => ?_
    cases e
    obtain ⟨hd, hn, hfd⟩ := hr X hX
    refine ⟨fun x hx => ⟨(hd x hx).1.trans (by simp [Pat.match]), fun δ hδ => ?_⟩, fun h u hu => ?_, fun x φ hf δ hδ => ?_⟩
    · simp only [Pat.match, Option.map_eq_some_iff] at hδ
      obtain ⟨d, he, rfl⟩ := hδ
      exact rels_append (L := L) (b := [a]) (y := (x, ())) (ys := ⟨(s.val, ()), (s.lift h).valid, trivial⟩) ((hd x hx).2 d he) ⟨hx.le (h.trans hX), trivial⟩
    · rcases List.mem_append.1 hu with hu | hu
      · exact hn h u hu
      · simp at hu; exact hu ▸ h
    · simp only [Pat.match, Option.map_eq_some_iff] at hδ
      obtain ⟨d, he, rfl⟩ := hδ
      exact frels_append (L := L) (b := [a]) (y := (x, ())) (ψ := (φ, ())) (ys := ⟨(s.val, ()), (s.lift h).valid, trivial⟩) (hfd x φ hf d he) ⟨hf.le (h.trans hX), trivial⟩
theorem encodePats_keeps {ts : List Ty} {Δ : List Ty} : (ps : Pats T ts Δ) → {t : TermTable} → (s : CodesIn L ts t) →
    KeepsOk (encodePats L ps s) fun X r => (∀ xs, Rels M L t ts xs s.val → Matches M L X (ps.match xs) r) ∧
      ((∀ u ∈ ts, u.isFn = false) → ∀ u ∈ Δ, u.isFn = false)
  | .nil, _, _ => by
    simp only [encodePats]
    exact .ofG (.bind (G.lit_keeps true) fun _ c hc X hX => ⟨fun _ _ => ⟨iff_of_true ((holds_of_den (hc X hX M)).2 rfl) rfl, fun _ _ => trivial⟩, by simp⟩)
  | .cons p ps, _, s => by
    simp only [encodePats]
    refine .bind (encodePat_keeps p _) fun h1 r1 hr1 => .bind (encodePats_keeps ps _) fun h2 r2 hr2 =>
      .ofG (.bind (G.andT_holds _ _) fun h3 m hm X hX => ⟨fun (x, xs) ⟨hx, hxs⟩ => ?_, fun h u hu => ?_⟩)
    · obtain ⟨a1, b1⟩ := (hr1 X (h2.trans (h3.trans hX))).1 x hx
      obtain ⟨a2, b2⟩ := (hr2 X (h3.trans hX)).1 xs (Rels.le h1 hxs)
      refine ⟨(hm X hX M).trans ((and_congr a1 a2).trans ?_), fun δ hδ => ?_⟩
      · simp only [Pats.match]
        cases p.match x <;> cases ps.match xs <;> simp
      · simp only [Pats.match, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hδ
        obtain ⟨a, ha, b, hb, rfl⟩ := hδ
        exact rels_append (y := b) (ys := r2.2.lift h3) (b1 a ha) (b2 b hb)
    · rcases List.mem_append.1 hu with hu | hu
      · exact (hr1 _ (h2.trans h3)).2.1 (h _ (by simp)) u hu
      · exact (hr2 _ h3).2 (fun u hu => h u (by simp [hu])) u hu
end
end Tazuna.Smt
