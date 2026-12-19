import Tazuna.Smt.Kept

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {M : SolverModel} {L : Layout}

/-- A record update's value, when its one variant `fs` stands for the alternatives `vs`, relates to the constructor of
the updated fields `ys`. -/
theorem relAlts_single {d : Nat} {fs : Alt Ty} : {vs : List (Alt Ty)} → (hfs : vs = [fs]) → (y : Ty.alts T vs) →
    (w : Val) → RelAlts L d 0 vs y w → (f : Ty.dens T fs.tys → Ty.dens T fs.tys) → (ys : List Val) →
    (∀ vals, w = .ctor d 0 vals → RelVs L fs.tys (Alts.only (cast (congrArg (Ty.alts T) hfs) y)) vals →
      RelVs L fs.tys (f (Alts.only (cast (congrArg (Ty.alts T) hfs) y))) ys) →
    RelAlts L d 0 vs (cast (congrArg (Ty.alts T) hfs).symm
      (Alts.inj ⟨0, by simp⟩ (f (Alts.only (cast (congrArg (Ty.alts T) hfs) y))))) (.ctor d 0 ys)
  | _, rfl, .inl y, _, ⟨vals, ev, hv⟩, _, _, hk => by
    simpa using relAlts_inj d 0 (vs := [fs]) ⟨0, by simp⟩ _ _ (hk vals (by simpa using ev) hv)
  | _, rfl, .inr e, _, _, _, _, _ => nomatch e

end


section
variable {M : SolverModel} {L : Layout}

variable {G : List Ty} (D : Defs T G) (look : {t : Ty} → Var G t → t.den T) (gs : GlobalEncodings L G)
  (gf : {t : Ty} → Var G t → Prop × Fitting T t)

theorem clauses_eval_some {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} {Δ : List Ty} (p : Pat T t Δ) (body : Expr T G (Δ ++ Γ) r)
    (rest : Clauses T G Γ t r sh ne) (ρ : Ty.dens T Γ) (x : t.den T) (h : ∃ s ∈ p.shape :: sh, Shape.Matches t s x)
    {δ : Ty.dens T Δ} (hm : p.match x = some δ) :
    ClausesAt.eval D look (.cons p body rest) ρ x h = ExprAt.eval D look body (Dens.append δ ρ) := by
  simp only [ClausesAt.eval]; split <;> simp_all

theorem clauses_eval_none {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} {Δ : List Ty} (p : Pat T t Δ) (body : Expr T G (Δ ++ Γ) r)
    (rest : Clauses T G Γ t r sh ne) (ρ : Ty.dens T Γ) (x : t.den T) (h : ∃ s ∈ p.shape :: sh, Shape.Matches t s x)
    (hm : p.match x = none) :
    ClausesAt.eval D look (.cons p body rest) ρ x h = ClausesAt.eval D look rest ρ x (ClausesAt.skip hm h) := by
  simp only [ClausesAt.eval]; split <;> simp_all

theorem clauses_fits_some {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} {Δ : List Ty} (p : Pat T t Δ)
    (body : Expr T G (Δ ++ Γ) r) (rest : Clauses T G Γ t r sh ne) (ρ : Ty.dens T Γ) (φ : Fittings T Γ) (x : t.den T) (fx : Fitting T t)
    (h : ∃ s ∈ p.shape :: sh, Shape.Matches t s x) {δ : Ty.dens T Δ} (hm : p.match x = some δ) :
    ClausesAt.fits L.count D look gf (.cons p body rest) ρ φ x fx h =
      ExprAt.fits L.count D look gf body (Dens.append δ ρ) (Fittings.append (p.fts fx) φ) := by
  simp only [ClausesAt.fits]; split <;> simp_all

theorem clauses_fits_none {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} {Δ : List Ty} (p : Pat T t Δ)
    (body : Expr T G (Δ ++ Γ) r) (rest : Clauses T G Γ t r sh ne) (ρ : Ty.dens T Γ) (φ : Fittings T Γ) (x : t.den T) (fx : Fitting T t)
    (h : ∃ s ∈ p.shape :: sh, Shape.Matches t s x) (hm : p.match x = none) :
    ClausesAt.fits L.count D look gf (.cons p body rest) ρ φ x fx h =
      ClausesAt.fits L.count D look gf rest ρ φ x fx (ClausesAt.skip hm h) := by
  simp only [ClausesAt.fits]; split <;> simp_all

end

/-- What the encodings of the globals, built once in `X`, claim: each is built in `X`, and is related and exact. -/
def GlobalFitsRel (X : TermTable) (M : SolverModel) (L : Layout) {G : List Ty} (look : {t : Ty} → Var G t → t.den T)
    (gf : {t : Ty} → Var G t → Prop × Fitting T t) (gs : GlobalEncodings L G) : Prop :=
  ∀ (t : Ty) (v : Var G t) s c (st : Interning), ((v.enc gs).run st).1 = .ok (s, c) →
    c.Valid X ∧ Code.Valid X t s ∧ (X.Holds M c → Rel M L X t (look v) s) ∧ (X.Holds M c ↔ (gf v).1) ∧
      (X.Holds M c → FRel M L X t (look v) (gf v).2 s)

theorem Var.enc_run {L : Layout} : {Γ : List Ty} → {t : Ty} → (v : Var Γ t) → (gs : GlobalEncodings L Γ) →
    (st : Interning) → ((v.enc gs).run st).2 = st
  | _ :: _, _, .here, (_, _), _ => rfl
  | _ :: _, _, .there v, (_, _), st => Var.enc_run v _ st

section
variable (M : SolverModel) (L : Layout)

/-- What an expression's code, built from codes `σ` valid in `S`, claims at `Y`: it is built in `Y`, and for every
environment related in `S`, related to the value `ev` gives and exact for the fitting `fi` gives. -/
abbrev EncClaim (S Y : TermTable) {Γ : List Ty} {t : Ty} (σ : Codes L Γ) (ev : Ty.dens T Γ → t.den T)
    (fi : Ty.dens T Γ → Fittings T Γ → Prop × Fitting T t) (sc : Code L t × Tm .bool) : Prop :=
  sc.2.Valid Y ∧ Code.Valid Y t sc.1 ∧ ∀ ρ, Rels M L S Γ ρ σ → (Y.Holds M sc.2 → Rel M L Y t (ev ρ) sc.1) ∧
    ∀ φ, FRels M L S Γ ρ φ σ → (Y.Holds M sc.2 ↔ (fi ρ φ).1) ∧ (Y.Holds M sc.2 → FRel M L Y t (ev ρ) (fi ρ φ).2 sc.1)

/-- `EncClaim` for a list of expressions. -/
abbrev EncsClaim (S Y : TermTable) {Γ : List Ty} {ts : List Ty} (σ : Codes L Γ) (ev : Ty.dens T Γ → Ty.dens T ts)
    (fi : Ty.dens T Γ → Fittings T Γ → Prop × Fittings T ts) (sc : Codes L ts × Tm .bool) : Prop :=
  sc.2.Valid Y ∧ Codes.Valid Y ts sc.1 ∧ ∀ ρ, Rels M L S Γ ρ σ → (Y.Holds M sc.2 → Rels M L Y ts (ev ρ) sc.1) ∧
    ∀ φ, FRels M L S Γ ρ φ σ → (Y.Holds M sc.2 ↔ (fi ρ φ).1) ∧ (Y.Holds M sc.2 → FRels M L Y ts (ev ρ) (fi ρ φ).2 sc.1)

/-- `EncClaim` for a list's items, whose fitting has no closure part. -/
abbrev ItemsClaim (S Y : TermTable) {Γ : List Ty} {t : Ty} (σ : Codes L Γ) (ev : Ty.dens T Γ → List (t.den T))
    (fi : Ty.dens T Γ → Fittings T Γ → Prop) (sc : List (Code L t) × Tm .bool) : Prop :=
  sc.2.Valid Y ∧ (∀ s ∈ sc.1, Code.Valid Y t s) ∧ (∀ ρ, (ev ρ).length = sc.1.length) ∧ ∀ ρ, Rels M L S Γ ρ σ →
    (Y.Holds M sc.2 → Forall2 (Rel M L Y t) (ev ρ) sc.1) ∧ ∀ φ, FRels M L S Γ ρ φ σ → (Y.Holds M sc.2 ↔ fi ρ φ)

/-- What a clause list's code, built on a scrutinee code `s` and codes `σ` valid in `S`, claims at `Y`: no code only
when there is no clause; else a code built in `Y`, related and exact for every related environment and scrutinee. -/
abbrev ClausesClaim (S Y : TermTable) {Γ : List Ty} {t r : Ty} {sh : List Shape} (σ : Codes L Γ) (s : Code L t)
    (ev : Ty.dens T Γ → (x : t.den T) → (∃ s ∈ sh, Shape.Matches t s x) → r.den T)
    (fi : Ty.dens T Γ → Fittings T Γ → (x : t.den T) → Fitting T t → (∃ s ∈ sh, Shape.Matches t s x) →
      Prop × Fitting T r)
    (o : Option (Code L r × Tm .bool)) : Prop :=
  (o = none → sh = []) ∧ ∀ v c, o = some (v, c) → c.Valid Y ∧ Code.Valid Y r v ∧ ∀ ρ x, Rels M L S Γ ρ σ →
    Rel M L S t x s → ∀ hx, (Y.Holds M c → Rel M L Y r (ev ρ x hx) v) ∧ ∀ φ fx, FRels M L S Γ ρ φ σ →
      FRel M L S t x fx s → (Y.Holds M c ↔ (fi ρ φ x fx hx).1) ∧
        (Y.Holds M c → FRel M L Y r (ev ρ x hx) (fi ρ φ x fx hx).2 v)

/-- What the code of a clause's arm (guard or body) claims at `Y`, for every scrutinee value the pattern `p` matches. -/
abbrev ArmClaim (S Y : TermTable) {Γ Δ : List Ty} {t r : Ty} (p : Pat T t Δ) (σ : Codes L Γ) (s : Code L t)
    (ev : Ty.dens T (Δ ++ Γ) → r.den T) (fi : Ty.dens T (Δ ++ Γ) → Fittings T (Δ ++ Γ) → Prop × Fitting T r)
    (sc : Code L r × Tm .bool) : Prop :=
  sc.2.Valid Y ∧ Code.Valid Y r sc.1 ∧ ∀ x δ, Rel M L S t x s → p.match x = some δ → ∀ ρ, Rels M L S Γ ρ σ →
    (Y.Holds M sc.2 → Rel M L Y r (ev (Dens.append δ ρ)) sc.1) ∧ ∀ φ fx, FRels M L S Γ ρ φ σ → FRel M L S t x fx s →
      (Y.Holds M sc.2 ↔ (fi (Dens.append δ ρ) (Fittings.append (p.fts fx) φ)).1) ∧
      (Y.Holds M sc.2 → FRel M L Y r (ev (Dens.append δ ρ)) (fi (Dens.append δ ρ) (Fittings.append (p.fts fx) φ)).2 sc.1)

end

section
variable {M : SolverModel} {L : Layout} {S S' Y : TermTable} {Γ : List Ty} {σ : Codes L Γ}

theorem EncClaim.rebase {t : Ty} {ev : Ty.dens T Γ → t.den T} {fi : Ty.dens T Γ → Fittings T Γ → Prop × Fitting T t}
    {sc : Code L t × Tm .bool} (h' : S.Le S') (h : EncClaim M L S' Y σ ev fi sc) : EncClaim M L S Y σ ev fi sc :=
  ⟨h.1, h.2.1, fun ρ hρ => ⟨(h.2.2 ρ (Rels.le h' hρ)).1, fun φ hφ => (h.2.2 ρ (Rels.le h' hρ)).2 φ (FRels.le h' hφ)⟩⟩

theorem EncsClaim.rebase {ts : List Ty} {ev : Ty.dens T Γ → Ty.dens T ts}
    {fi : Ty.dens T Γ → Fittings T Γ → Prop × Fittings T ts} {sc : Codes L ts × Tm .bool} (h' : S.Le S')
    (h : EncsClaim M L S' Y σ ev fi sc) : EncsClaim M L S Y σ ev fi sc :=
  ⟨h.1, h.2.1, fun ρ hρ => ⟨(h.2.2 ρ (Rels.le h' hρ)).1, fun φ hφ => (h.2.2 ρ (Rels.le h' hρ)).2 φ (FRels.le h' hφ)⟩⟩

theorem ItemsClaim.rebase {t : Ty} {ev : Ty.dens T Γ → List (t.den T)} {fi : Ty.dens T Γ → Fittings T Γ → Prop}
    {sc : List (Code L t) × Tm .bool} (h' : S.Le S') (h : ItemsClaim M L S' Y σ ev fi sc) :
    ItemsClaim M L S Y σ ev fi sc :=
  ⟨h.1, h.2.1, h.2.2.1, fun ρ hρ => ⟨(h.2.2.2 ρ (Rels.le h' hρ)).1,
    fun φ hφ => (h.2.2.2 ρ (Rels.le h' hρ)).2 φ (FRels.le h' hφ)⟩⟩

theorem ClausesClaim.rebase {t r : Ty} {sh : List Shape} {s : Code L t}
    {ev : Ty.dens T Γ → (x : t.den T) → (∃ s ∈ sh, Shape.Matches t s x) → r.den T}
    {fi : Ty.dens T Γ → Fittings T Γ → (x : t.den T) → Fitting T t → (∃ s ∈ sh, Shape.Matches t s x) →
      Prop × Fitting T r} {o : Option (Code L r × Tm .bool)} (h' : S.Le S')
    (h : ClausesClaim M L S' Y σ s ev fi o) : ClausesClaim M L S Y σ s ev fi o :=
  ⟨h.1, fun v c e => by
    obtain ⟨hc, hv, hr⟩ := h.2 v c e
    exact ⟨hc, hv, fun ρ x hρ hx hsx => ⟨(hr ρ x (Rels.le h' hρ) (Rel.le h' hx) hsx).1, fun φ fx hφ hfx =>
      (hr ρ x (Rels.le h' hρ) (Rel.le h' hx) hsx).2 φ fx (FRels.le h' hφ) (FRel.le h' hfx)⟩⟩⟩

/-- An arm's claim from its code's claim over the environment the pattern's binds extend. -/
theorem ArmClaim.of_enc {S1 : TermTable} {Δ : List Ty} {t r : Ty} {p : Pat T t Δ} {s : Code L t} {δs : Codes L Δ}
    {ev : Ty.dens T (Δ ++ Γ) → r.den T} {fi : Ty.dens T (Δ ++ Γ) → Fittings T (Δ ++ Γ) → Prop × Fitting T r}
    {sc : Code L r × Tm .bool} (hle : S.Le S1)
    (hr : ∀ x, Rel M L S t x s → ∀ δ, p.match x = some δ → Rels M L S1 Δ δ δs)
    (hf : ∀ x φ, FRel M L S t x φ s → ∀ δ, p.match x = some δ → FRels M L S1 Δ δ (p.fts φ) δs)
    (h : EncClaim M L S1 Y (Codes.append δs σ) ev fi sc) : ArmClaim M L S Y p σ s ev fi sc :=
  ⟨h.1, h.2.1, fun x δ hx hδ ρ hρ => by
    have hr' := rels_append _ _ _ _ (hr x hx δ hδ) (Rels.le hle hρ)
    exact ⟨(h.2.2 _ hr').1, fun φ fx hφ hfx =>
      (h.2.2 _ hr').2 _ (frels_append _ _ _ _ _ _ (hf x fx hfx δ hδ) (FRels.le hle hφ))⟩⟩

theorem EncClaim.map {t u : Ty} {ev : Ty.dens T Γ → t.den T} {fi : Ty.dens T Γ → Fittings T Γ → Prop × Fitting T t}
    {x : Code L t} {c : Tm .bool} (h : EncClaim M L S Y σ ev fi (x, c)) {ev' : Ty.dens T Γ → u.den T} {s : Code L u}
    (hv : Code.Valid Y u s) (hr : ∀ ρ, Rel M L Y t (ev ρ) x → Rel M L Y u (ev' ρ) s) (hn : u.isFn = false) :
    EncClaim M L S Y σ ev' (fun ρ φ => ((fi ρ φ).1, Fitting.dflt _)) (s, c) :=
  ⟨h.1, hv, fun ρ hρ => ⟨fun hh => hr ρ ((h.2.2 ρ hρ).1 hh),
    fun φ hφ => ⟨((h.2.2 ρ hρ).2 φ hφ).1, fun _ => frel_of_notFn hn _ _ _⟩⟩⟩

theorem EncsClaim.map {ts : List Ty} {u : Ty} {ev : Ty.dens T Γ → Ty.dens T ts}
    {fi : Ty.dens T Γ → Fittings T Γ → Prop × Fittings T ts} {xs : Codes L ts} {c : Tm .bool}
    (h : EncsClaim M L S Y σ ev fi (xs, c)) {ev' : Ty.dens T Γ → u.den T} {s : Code L u}
    (hv : Code.Valid Y u s) (hr : ∀ ρ, Rels M L Y ts (ev ρ) xs → Rel M L Y u (ev' ρ) s) (hn : u.isFn = false) :
    EncClaim M L S Y σ ev' (fun ρ φ => ((fi ρ φ).1, Fitting.dflt _)) (s, c) :=
  ⟨h.1, hv, fun ρ hρ => ⟨fun hh => hr ρ ((h.2.2 ρ hρ).1 hh),
    fun φ hφ => ⟨((h.2.2 ρ hρ).2 φ hφ).1, fun _ => frel_of_notFn hn _ _ _⟩⟩⟩

end

theorem drop_eq_cons {α : Type} {l vs : List α} {v : α} {j : Nat} (h : l.drop j = v :: vs) :
    l[j]? = some v ∧ l.drop (j + 1) = vs := by
  refine ⟨by rw [← List.head?_drop, h]; rfl, ?_⟩
  rw [← List.drop_drop, h]; rfl

section
variable {M : SolverModel} {L : Layout} {G : List Ty} (D : Defs T G) (look : {t : Ty} → Var G t → t.den T)
  (gs : GlobalEncodings L G) (gf : {t : Ty} → Var G t → Prop × Fitting T t)
  (X : TermTable) (hgf : GlobalFitsRel X M L look gf gs)
include hgf

set_option linter.unusedSectionVars false

mutual
/-- An expression's code, built from codes `σ` valid at the start: built in the end table, and for every related
environment, related to the expression's value and exact for its fitting. -/
theorem encode_exact {Γ : List Ty} {t : Ty} : (e : Expr T G Γ t) → (σ : Codes L Γ) → (st : Interning) →
    X.Le st.tab → Codes.Valid st.tab Γ σ →
    MadeOk st ((encode L gs e σ).run st) (EncClaim M L st.tab · σ (ExprAt.eval D look e) (ExprAt.fits L.count D look gf e))
  | .int n, _, _, _, _ => (MadeOk.withTT (B.int_made n)).mono fun Y sc _ h =>
      ⟨h.1, fun _ e => Option.some.inj e ▸ h.2.2.1, fun _ _ =>
        ⟨fun _ => ⟨h.2.2.1, (RelWith_int L).2 (h.2.2.2.1 M)⟩, fun _ _ => tt_fits rfl h.2.2.2.2⟩⟩
  | .str x, _, _, _, _ => (MadeOk.withTT (B.str_made x)).mono fun Y sc _ h =>
      ⟨h.1, fun _ e => Option.some.inj e ▸ h.2.2.1, fun _ _ =>
        ⟨fun _ => ⟨h.2.2.1, (RelWith_str L).2 (h.2.2.2.1 M)⟩, fun _ _ => tt_fits rfl h.2.2.2.2⟩⟩
  | .bool b, _, _, _, _ => (MadeOk.withTT (B.lit_made b)).mono fun Y sc _ h =>
      ⟨h.1, fun _ e => Option.some.inj e ▸ h.2.2.1, fun _ _ =>
        ⟨fun _ => ⟨h.2.2.1, (RelWith_bool L).2 (by rw [h.2.2.2.1 M]; cases b <;> rfl)⟩, fun _ _ => tt_fits rfl h.2.2.2.2⟩⟩
  | .var v, σ, _, _, hσ => MadeOk.pureTT.mono fun Y sc _ h => by
      obtain ⟨sc1, sc2⟩ := sc
      obtain ⟨hc, hle, e, htt⟩ := h
      dsimp only at e hc htt ⊢
      subst e
      exact ⟨hc, (var_valid v hσ).le hle, fun ρ hρ => ⟨fun _ => Rel.le hle (var_rel v ρ σ hρ),
        fun φ hφ => ⟨⟨fun _ => trivial, fun _ => htt M⟩, fun _ => FRel.le hle (var_frel v ρ φ σ hφ)⟩⟩⟩
  | .global v, _, st, hX, _ => by
    change MadeOk st ((v.enc gs).run st) _
    refine ⟨by rw [Var.enc_run]; exact TermTable.Le.refl _, fun Y hY a ha => ?_⟩
    rw [Var.enc_run] at hY
    obtain ⟨s, c⟩ := a
    obtain ⟨hc, hs, hr, hiff, hf⟩ := hgf _ v s c st ha
    have hXY := hX.trans hY
    have hh := TermTable.Holds.le hXY (M := M) hc.1
    exact ⟨hc.le hXY, hs.le hXY, fun _ _ => ⟨fun h => Rel.le hXY (hr (hh.1 h)),
      fun _ _ => ⟨hh.trans hiff, fun h => FRel.le hXY (hf (hh.1 h))⟩⟩⟩
  | .lam body, σ, st, hX, hσ => MadeOk.pureTT.mono fun Y sc _ h => by
      obtain ⟨sc1, sc2⟩ := sc
      obtain ⟨hc, hle, e, htt⟩ := h
      dsimp only at e hc htt ⊢
      subst e
      refine ⟨hc, fun st' ss hY hss => ?_, fun ρ hρ => ⟨fun _ => ?_, fun φ hφ =>
        ⟨⟨fun _ => trivial, fun _ => htt M⟩, fun _ => ?_⟩⟩⟩
      · exact (encode_exact body (Codes.append ss σ) st' (hX.trans (hle.trans hY))
          (codes_valid_append hss (hσ.le (hle.trans hY)))).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
      · rw [Rel]
        intro st' ss hY hss
        refine (encode_exact body (Codes.append ss σ) st' (hX.trans (hle.trans hY))
          (codes_valid_append hss (hσ.le (hle.trans hY)))).mono fun _ _ _ h => ⟨h.1, h.2.1, fun xs hxs hh => ?_⟩
        exact (h.2.2 _ (rels_append _ _ _ _ hxs (Rels.le (hle.trans hY) hρ))).1 hh
      · intro st' ss hY hss
        refine (encode_exact body (Codes.append ss σ) st' (hX.trans (hle.trans hY))
          (codes_valid_append hss (hσ.le (hle.trans hY)))).mono fun _ _ _ h => fun xs φs hxs hφs => ?_
        exact (h.2.2 _ (rels_append _ _ _ _ hxs (Rels.le (hle.trans hY) hρ))).2 _
          (frels_append _ _ _ _ _ _ hφs (FRels.le (hle.trans hY) hφ))
  | .prim p args hp pl, _, st, _, _ => by
    simp only [encode]
    refine MadeOk.placedB (MadeOk.bind (MadeOk.ofExcept (P := fun _ s => primCode L p pl.lit args hp = .ok s)
      fun _ h _ _ => h) fun s st1 h1 hs => MadeOk.pureTT.mono fun Y sc _ h => ?_)
    obtain ⟨sc1, sc2⟩ := sc
    obtain ⟨hc, hle, e, htt⟩ := h
    dsimp only at e hc htt ⊢
    subst e
    have hp' := primCode_ok (M := M) p pl args hp s (hs _ (TermTable.Le.refl _)) Y
    exact ⟨hc, (rel_valid hp'.1).placed, fun _ _ => ⟨fun _ => rel_placed hp'.1,
      fun _ _ => ⟨⟨fun _ => trivial, fun _ => htt M⟩, fun _ => frel_placed hp'.2⟩⟩⟩
  | .not e, σ, st, hX, hσ => by
    simp only [encode]
    refine MadeOk.bind (encode_exact e σ st hX hσ) fun xc st1 h1 hxc => ?_
    obtain ⟨x, c⟩ := xc
    have hx1 := hxc _ (TermTable.Le.refl _)
    refine MadeOk.bind (MadeOk.ofB (B.not_made (hx1.2.1 x rfl))) fun n st2 h2 hn => MadeOk.pure fun Y hY => ?_
    obtain ⟨hcv, -, hrest⟩ := hxc Y (h2.trans hY)
    refine ⟨hcv, fun _ e => Option.some.inj e ▸ (hn Y hY).1, fun ρ hρ =>
      ⟨fun hh => ⟨(hn Y hY).1, (RelWith_bool L).2 ?_⟩, fun φ hφ => ⟨((hrest ρ hρ).2 φ hφ).1, fun _ => trivial⟩⟩⟩
    have := (RelWith_bool L).1 ((hrest ρ hρ).1 hh).2
    rw [(hn Y hY).2 M, this]
    rfl
  | .neg e, σ, st, hX, hσ => by
    simp only [encode]
    refine MadeOk.bind (encode_exact e σ st hX hσ) fun xc st1 h1 hxc => ?_
    obtain ⟨x, c⟩ := xc
    have hx1 := hxc _ (TermTable.Le.refl _)
    refine MadeOk.bind (MadeOk.ofB (B.int_made 0)) fun z st2 h2 hz => ?_
    refine MadeOk.bind (MadeOk.ofB (B.sub_made (hz _ (TermTable.Le.refl _)).1 ((hx1.2.1 x rfl).le h2)))
      fun n st3 h3 hn => MadeOk.pure fun Y hY => ?_
    obtain ⟨hcv, -, hrest⟩ := hxc Y (h2.trans (h3.trans hY))
    refine ⟨hcv, fun _ e => Option.some.inj e ▸ (hn Y hY).1, fun ρ hρ =>
      ⟨fun hh => ⟨(hn Y hY).1, (RelWith_int L).2 ?_⟩, fun φ hφ => ⟨((hrest ρ hρ).2 φ hφ).1, fun _ => trivial⟩⟩⟩
    have := (RelWith_int L).1 ((hrest ρ hρ).1 hh).2
    rw [(hn Y hY).2 M, this, (hz Y (h3.trans hY)).2 M]
    simp only [ExprAt.eval, Val.toInt]
    exact congrArg Val.int (by omega)
  | .bin op l r pl, σ, st, hX, hσ => by
    simp only [encode]
    refine MadeOk.placedB (MadeOk.bind (MadeOk.bothB (Q := fun Y => EncClaim M L st.tab Y σ (ExprAt.eval D look r)
      (ExprAt.fits L.count D look gf r)) (encode_exact l σ st hX hσ) fun st' h' =>
      (encode_exact r σ st' (hX.trans h') (hσ.le h')).mono fun _ _ _ h => EncClaim.rebase h' h) fun ab st1 h1 hab => ?_)
    obtain ⟨⟨x, c1⟩, ⟨y, c2⟩⟩ := ab
    have hab1 := hab _ (TermTable.Le.refl _)
    refine MadeOk.bind (encodeBin_made (M := M) op hab1.1.2.1 hab1.2.2.1) fun z st2 h2 hz => ?_
    refine MadeOk.bind (MadeOk.ofB (B.andT_holds (hab1.1.1.le h2) (hab1.2.1.le h2))) fun c st3 h3 hc =>
      MadeOk.pure fun Y hY => ?_
    obtain ⟨⟨_, _, hl⟩, ⟨_, _, hr⟩⟩ := hab Y (h2.trans (h3.trans hY))
    have hzY := hz Y (h3.trans hY)
    refine ⟨(hc Y hY).1, hzY.1, fun ρ hρ => ⟨fun hh => ?_, fun φ hφ =>
      ⟨?_, fun _ => frel_of_notFn (by cases op <;> rfl) _ _ _⟩⟩⟩
    · have hh' := ((hc Y hY).2 M).1 hh
      exact hzY.2 _ _ ((hl ρ hρ).1 hh'.1) ((hr ρ hρ).1 hh'.2)
    · rw [(hc Y hY).2 M, ((hl ρ hρ).2 φ hφ).1, ((hr ρ hρ).2 φ hφ).1]; rfl
  | .let_ e body, σ, st, hX, hσ => by
    simp only [encode]
    refine MadeOk.bind (encode_exact e σ st hX hσ) fun xc st1 h1 hxc => ?_
    obtain ⟨s, c1⟩ := xc
    have he1 := hxc _ (TermTable.Le.refl _)
    refine MadeOk.bind (encode_exact body (s, σ) st1 (hX.trans h1) ⟨he1.2.1, hσ.le h1⟩) fun rc st2 h2 hrc => ?_
    obtain ⟨r, c2⟩ := rc
    have hb2 := hrc _ (TermTable.Le.refl _)
    refine MadeOk.bind (MadeOk.ofB (B.andT_holds (he1.1.le h2) hb2.1)) fun c st3 h3 hc => MadeOk.pure fun Y hY => ?_
    have hb := hrc Y (h3.trans hY)
    have hcY := hc Y hY
    have back := TermTable.Holds.le (h2.trans (h3.trans hY)) (M := M) he1.1.1
    refine ⟨hcY.1, hb.2.1, fun ρ hρ => ?_⟩
    have hrel1 : st1.tab.Holds M c1 → Rels M L st1.tab (_ :: Γ) (ExprAt.eval D look e ρ, ρ) (s, σ) :=
      fun h => ⟨(he1.2.2 ρ hρ).1 h, Rels.le h1 hρ⟩
    refine ⟨fun hh => ?_, fun φ hφ => ?_⟩
    · have hh' := (hcY.2 M).1 hh
      exact (hb.2.2 _ (hrel1 (back.1 hh'.1))).1 hh'.2
    · have hf1 := (he1.2.2 ρ hρ).2 φ hφ
      have hfr : st1.tab.Holds M c1 → FRels M L st1.tab (_ :: Γ) (ExprAt.eval D look e ρ, ρ)
          ((ExprAt.fits L.count D look gf e ρ φ).2, φ) (s, σ) := fun h => ⟨hf1.2 h, FRels.le h1 hφ⟩
      refine ⟨(hcY.2 M).trans ⟨fun ⟨p1, p2⟩ => ?_, fun ⟨p1, p2⟩ => ?_⟩, fun hh => ?_⟩
      · have q1 := back.1 p1
        exact ⟨hf1.1.1 q1, ((hb.2.2 _ (hrel1 q1)).2 _ (hfr q1)).1.1 p2⟩
      · have q1 := hf1.1.2 p1
        exact ⟨back.2 q1, ((hb.2.2 _ (hrel1 q1)).2 _ (hfr q1)).1.2 p2⟩
      · have hh' := (hcY.2 M).1 hh
        have q1 := back.1 hh'.1
        exact ((hb.2.2 _ (hrel1 q1)).2 _ (hfr q1)).2 hh'.2
  | .call f args, σ, st, hX, hσ => by
    simp only [encode]
    refine MadeOk.bind (MadeOk.bothB (Q := fun Y => EncsClaim M L st.tab Y σ (ExprsAt.eval D look args)
      (ExprsAt.fits L.count D look gf args)) (encode_exact f σ st hX hσ) fun st' h' =>
      (encodes_exact args σ st' (hX.trans h') (hσ.le h')).mono fun _ _ _ h => EncsClaim.rebase h' h)
      fun ab st1 h1 hab => ?_
    obtain ⟨⟨sf, c1⟩, ⟨ss, c2⟩⟩ := ab
    have hab1 := hab _ (TermTable.Le.refl _)
    obtain ⟨⟨hv1, hvf, hf⟩, ⟨hv2, hvs, ha⟩⟩ := hab1
    have hrun := MadeOk.forall_imp (C := fun ρφ : Ty.dens T Γ × Fittings T Γ => Rels M L st.tab Γ ρφ.1 σ ∧
        FRels M L st.tab Γ ρφ.1 ρφ.2 σ ∧ st1.tab.Holds M c1 ∧ st1.tab.Holds M c2)
      (MadeOk.forall_imp (C := fun ρ : Ty.dens T Γ => Rels M L st.tab Γ ρ σ ∧ st1.tab.Holds M c1 ∧
        st1.tab.Holds M c2) (hvf st1 ss (TermTable.Le.refl _) hvs) fun ρ ⟨hρ, q1, q2⟩ =>
        ((hf ρ hρ).1 q1 st1 ss (TermTable.Le.refl _) hvs).mono fun _ _ _ h => h.2.2 _ ((ha ρ hρ).1 q2))
      fun ρφ ⟨hρ, hφ, q1, q2⟩ =>
        (((hf ρφ.1 hρ).2 ρφ.2 hφ).2 q1 st1 ss (TermTable.Le.refl _) hvs).mono fun _ _ _ h =>
          h _ _ ((ha ρφ.1 hρ).1 q2) (((ha ρφ.1 hρ).2 ρφ.2 hφ).2 q2)
    refine MadeOk.bind hrun fun rc st2 h2 hrc => ?_
    obtain ⟨r, c3⟩ := rc
    have hr2 := hrc _ (TermTable.Le.refl _)
    refine MadeOk.bind (MadeOk.ofB (B.andT_holds (hv2.le h2) hr2.1.1.1)) fun c23 st3 h3 h23 => ?_
    refine MadeOk.bind (MadeOk.ofB (B.andT_holds (hv1.le (h2.trans h3)) (h23 _ (TermTable.Le.refl _)).1))
      fun c st4 h4 hc => MadeOk.pure fun Y hY => ?_
    have hrY := hrc Y (h3.trans (h4.trans hY))
    have hcY := hc Y hY
    have h23Y := h23 Y (h4.trans hY)
    have hle : st1.tab.Le Y := h2.trans (h3.trans (h4.trans hY))
    have b1 := TermTable.Holds.le hle (M := M) hv1.1
    have b2 := TermTable.Holds.le hle (M := M) hv2.1
    have split : Y.Holds M c ↔ Y.Holds M c1 ∧ Y.Holds M c2 ∧ Y.Holds M c3 := by rw [hcY.2 M, h23Y.2 M]
    refine ⟨hcY.1, hrY.1.1.2, fun ρ hρ => ⟨fun hh => ?_, fun φ hφ => ?_⟩⟩
    · obtain ⟨p1, p2, p3⟩ := split.1 hh
      exact hrY.1.2 ρ ⟨hρ, b1.1 p1, b2.1 p2⟩ p3
    · have hf' := (hf ρ hρ).2 φ hφ
      have ha' := (ha ρ hρ).2 φ hφ
      refine ⟨split.trans ⟨fun ⟨p1, p2, p3⟩ => ?_, fun ⟨p1, p2, p3⟩ => ?_⟩, fun hh => ?_⟩
      · have q1 := b1.1 p1
        have q2 := b2.1 p2
        exact ⟨hf'.1.1 q1, ha'.1.1 q2, (hrY.2 (ρ, φ) ⟨hρ, hφ, q1, q2⟩).1.1 p3⟩
      · have q1 := hf'.1.2 p1
        have q2 := ha'.1.2 p2
        exact ⟨b1.2 q1, b2.2 q2, (hrY.2 (ρ, φ) ⟨hρ, hφ, q1, q2⟩).1.2 p3⟩
      · obtain ⟨p1, p2, p3⟩ := split.1 hh
        exact (hrY.2 (ρ, φ) ⟨hρ, hφ, b1.1 p1, b2.1 p2⟩).2 p3
  | .closeRequest .., _, _, _, _ => by
    simp only [encode]
    exact ⟨TermTable.Le.refl _, fun _ _ _ e => nomatch e⟩
  | @ExprAt.ctor _ _ _ _ i args v es pl, σ, st, hX, hσ => by
    simp only [encode]
    refine MadeOk.placedB (MadeOk.bind (encodes_exact es σ st hX hσ) fun sc st1 h1 hsc => ?_)
    obtain ⟨ss, c⟩ := sc
    have hs1 := hsc _ (TermTable.Le.refl _)
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ fs => Codes.sorted? _ ss = some fs) fun _ h _ _ => need_ok.1 h)
      fun fs st2 h2 hfs => ?_
    have hfs' := hfs _ (TermTable.Le.refl _)
    refine MadeOk.bind (adtCtor_made v ((hs1.2.1.le h2).allValid hfs')) fun t' st3 h3 ht => MadeOk.pure fun Y hY => ?_
    have htY := ht Y hY
    exact (hsc Y (h2.trans (h3.trans hY))).map (fun _ e => Option.some.inj e ▸ htY.1)
      (fun ρ hr => ⟨htY.1, htY.2 M _ (rels_sorted hfs' _ hr)⟩) rfl
  | @ExprAt.tuple _ _ _ _ ts es pl, σ, st, hX, hσ => by
    simp only [encode]
    refine MadeOk.placedB (MadeOk.bind (encodes_exact es σ st hX hσ) fun sc st1 h1 hsc => ?_)
    obtain ⟨ss, c⟩ := sc
    have hs1 := hsc _ (TermTable.Le.refl _)
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ fs => Codes.sorted? _ ss = some fs) fun _ h _ _ => need_ok.1 h)
      fun fs st2 h2 hfs => ?_
    have hfs' := hfs _ (TermTable.Le.refl _)
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ F => Found.of L T (.tuple ts) = .ok F) fun _ h _ _ => h)
      fun F st3 h3 _ => ?_
    refine MadeOk.bind (MadeOk.ofB (B.ctor_made (d := F.d) (k := 0) ((hs1.2.1.le (h2.trans h3)).allValid hfs')))
      fun t' st4 h4 ht => MadeOk.pure fun Y hY => ?_
    have htY := ht Y hY
    have hv : (F.term t').Valid Y := by simp only [Found.term, Tm.ofFound]; exact htY.1.cast _
    refine (hsc Y (h2.trans (h3.trans (h4.trans hY)))).map (fun _ e => Option.some.inj e ▸ hv)
      (fun ρ hr => ⟨hv, (RelWith_tuple L).2 ⟨F.d, F.n, _, F.h, ?_, rels_sorted hfs' _ hr⟩⟩) rfl
    simp only [Found.term, Tm.ofFound, Tm.cast_id, htY.2 M]
  | @ExprAt.close _ _ _ _ Γ' _ site env hΓ hF _ _, σ, st, hX, hσ => by
    simp only [encode]
    refine MadeOk.placedB (MadeOk.bind (encodes_exact env σ st hX hσ) fun sc st1 h1 hsc => ?_)
    obtain ⟨ss, c⟩ := sc
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ fs => Codes.sorted? _ ss = some fs) fun _ h _ _ => need_ok.1 h)
      fun fs st2 h2 hfs => MadeOk.pure fun Y hY => ?_
    have hfs' := hfs _ (TermTable.Le.refl _)
    have hv : Y.AllValid fs := ((hsc Y (h2.trans hY)).2.1.allValid hfs')
    exact (hsc Y (h2.trans hY)).map hv (fun ρ hr => ⟨hv, rfl, rfl, relVs_up Γ' hΓ _ _ (by
      erw [Ty.up_down]; exact rels_sorted hfs' _ hr)⟩) rfl
  | @ExprAt.index _ _ _ _ ts e k pl, σ, st, hX, hσ => by
    simp only [encode]
    refine MadeOk.placedB (MadeOk.bind (encode_exact e σ st hX hσ) fun sc st1 h1 hsc => ?_)
    obtain ⟨x, c⟩ := sc
    have hx1 := (hsc _ (TermTable.Le.refl _)).2.1.sorted rfl
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ F => Found.of L T (.tuple ts) = .ok F) fun _ h _ _ => h)
      fun F st2 h2 _ => ?_
    refine MadeOk.bind (MadeOk.ofB (B.sel_made (k := 0) (j := k.val) ((hx1.le h2).cast (s' := .dt F.d) _)))
      fun r st3 h3 hr => ?_
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ s => Code.ofSorted? (ts.get k) r = some s)
      fun _ h _ _ => need_ok.1 h) fun s st4 h4 hs => MadeOk.pure fun Y hY => ?_
    have hs' := hs _ (TermTable.Le.refl _)
    have hrY := hr Y (h4.trans hY)
    refine (hsc Y (h2.trans (h3.trans (h4.trans hY)))).map
      (Code.valid_of_sorted (sorted?_of_ofSorted? hs') hrY.1) (fun ρ hx => ?_) (ofSorted_notFn hs')
    refine (rel_ofSorted? hs' _).2 ⟨hrY.1, ?_⟩
    obtain ⟨d', n', vals, hf', ev, hv⟩ := (RelWith_tuple L).1 hx.2
    obtain rfl := find_det F.h hf'
    obtain ⟨w, hw, hrel⟩ := relVs_get _ _ hv k
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hw
    rw [hrY.2 M, Tm.cast_id, ev, SolverModel.sel_self _ hl]
    exact hrel
  | @ExprAt.field _ _ _ _ i args ft _ k hk e pl, σ, st, hX, hσ => by
    simp only [encode]
    refine MadeOk.placedB (MadeOk.bind (encode_exact e σ st hX hσ) fun sc st1 h1 hsc => ?_)
    obtain ⟨x, c⟩ := sc
    have hx1 := (hsc _ (TermTable.Le.refl _)).2.1.sorted rfl
    split
    · rename_i d n hf
      refine MadeOk.bind (MadeOk.ofB (fieldT_made d k 0 ((TypeDecl.altsAt T i args).length - 1)
        (hx1.cast (s' := .dt d) _))) fun r st2 h2 hr => ?_
      refine MadeOk.bind (MadeOk.ofExcept (P := fun _ s => Code.ofSorted? ft r = some s)
        fun _ h _ _ => need_ok.1 h) fun s st3 h3 hs => MadeOk.pure fun Y hY => ?_
      have hs' := hs _ (TermTable.Le.refl _)
      have hrY := hr Y (h3.trans hY)
      refine (hsc Y (h2.trans (h3.trans hY))).map
        (Code.valid_of_sorted (sorted?_of_ofSorted? hs') hrY.1) (fun ρ hx => ?_) (ofSorted_notFn hs')
      refine (rel_ofSorted? hs' _).2 ⟨hrY.1, ?_⟩
      obtain ⟨d', n', hf', hr'⟩ := (RelWith_adt L).1 hx.2
      obtain rfl := find_det hf hf'
      obtain ⟨vals, ev, hv⟩ := relAlts_view d 0 _ _ _ hr'
      have hlt := (Alts.view (Adt.toAlts (ExprAt.eval D look e ρ))).1.isLt
      obtain ⟨w, hw, hrel⟩ := relVs_field _ _ hv k _
      rw [hrY.2 M _ _ w (by rw [Tm.cast_id]; exact ev) hw (by omega) (by omega)]
      exact hrel
    · exact ⟨TermTable.Le.refl _, fun _ _ _ e => nomatch e⟩
  | @ExprAt.update _ _ _ _ i args fs hfs e p pl, σ, st, hX, hσ => by
    simp only [encode]
    refine MadeOk.placedB (MadeOk.bind (encode_exact e σ st hX hσ) fun sc st1 h1 hsc => ?_)
    obtain ⟨x, c1⟩ := sc
    have hx1 := hsc _ (TermTable.Le.refl _)
    split
    · rename_i d n hf
      refine MadeOk.bind (encodePatch_exact p σ st1 (hX.trans h1) (hσ.le h1) d _ 0
        ((hx1.2.1.sorted rfl).cast (s' := .dt d) _)) fun yc st2 h2 hyc => ?_
      obtain ⟨ys, c2⟩ := yc
      have hy2 := hyc _ (TermTable.Le.refl _)
      refine MadeOk.bind (MadeOk.ofB (B.ctor_made (d := d) (k := 0) hy2.1)) fun t' st3 h3 ht => ?_
      refine MadeOk.bind (MadeOk.ofB (B.andT_holds (hx1.1.le (h2.trans h3)) (hy2.2.1.le h3)))
        fun c st4 h4 hc => MadeOk.pure fun Y hY => ?_
      have htY := ht Y (h4.trans hY)
      have hcY := hc Y hY
      obtain ⟨-, -, he⟩ := hsc Y (h2.trans (h3.trans (h4.trans hY)))
      obtain ⟨-, -, hp⟩ := hyc Y (h3.trans (h4.trans hY))
      have hv : (Tm.ofFound hf t').Valid Y := by simp only [Tm.ofFound]; exact htY.1.cast _
      refine ⟨hcY.1, fun _ e => Option.some.inj e ▸ hv, fun ρ hρ => ⟨fun hh => ?_, fun φ hφ =>
        ⟨?_, fun _ => frel_of_notFn rfl _ _ _⟩⟩⟩
      · have hh' := (hcY.2 M).1 hh
        obtain ⟨d', n', hf', hr⟩ := (RelWith_adt L).1 ((he ρ hρ).1 hh'.1).2
        obtain rfl := find_det hf hf'
        refine ⟨hv, (RelWith_adt L).2 ⟨d, n, hf, ?_⟩⟩
        simp only [ExprAt.eval, Adt.toAlts_ofAlts, Tm.ofFound, Tm.cast_id, htY.2 M]
        exact relAlts_single hfs _ _ hr _ _ fun vals ev hv' =>
          (hp ρ (Rels.le h1 hρ)).1 hh'.2 _ vals (by rw [Tm.cast_id]; exact ev) hv'
      · rw [hcY.2 M, ((he ρ hρ).2 φ hφ).1, (hp ρ (Rels.le h1 hρ)).2 φ (FRels.le h1 hφ)]; rfl
    · exact ⟨TermTable.Le.refl _, fun _ _ _ e => nomatch e⟩
  | @ExprAt.list _ _ _ _ t items pl, σ, st, hX, hσ => by
    simp only [encode]
    refine MadeOk.placedB (MadeOk.bind (encodeItems_exact items σ st hX hσ) fun sc st1 h1 hsc => ?_)
    obtain ⟨ss, c1⟩ := sc
    have hs1 := hsc _ (TermTable.Le.refl _)
    refine MadeOk.bind (MadeOk.mapM (R := fun s X y => y.Valid X ∧ Code.sorted? t s = some y) ss
      fun s hs st' h' => MadeOk.sortedE ((hs1.2.1 s hs).le h')) fun ts st2 h2 hts => ?_
    have hts2 := hts _ (TermTable.Le.refl _)
    refine MadeOk.bind (listOf_made (M := M) fun y hy => by
      obtain ⟨_, _, h⟩ := forall2_mem_right hts2 y hy; exact h.1) fun rc st3 h3 hrc => ?_
    obtain ⟨r, c2⟩ := rc
    have hr3 := hrc _ (TermTable.Le.refl _)
    refine MadeOk.bind (MadeOk.ofB (B.andT_holds (hs1.1.le (h2.trans h3)) hr3.2.1)) fun c st4 h4 hc =>
      MadeOk.pure fun Y hY => ?_
    have hcY := hc Y hY
    have hrY := hrc Y (h4.trans hY)
    obtain ⟨-, -, hl, hi⟩ := hsc Y (h2.trans (h3.trans (h4.trans hY)))
    have hlen : ts.length = ss.length := (forall2_length hts2).symm
    refine ⟨hcY.1, fun _ e => Option.some.inj e ▸ hrY.1, fun ρ hρ => ⟨fun hh => ?_, fun φ hφ =>
      ⟨?_, fun _ => frel_of_notFn rfl _ _ _⟩⟩⟩
    · have hh' := (hcY.2 M).1 hh
      exact hrY.2.2.1 _ (items_terms (w := .unencodable (.function t)) ((hi ρ hρ).1 hh'.1)
        (forall2_imp (fun _ _ h => need_ok.2 h.2) hts2)) hh'.2
    · rw [hcY.2 M, (hi ρ hρ).2 φ hφ, hrY.2.2.2, hlen, ← hl ρ]; rfl
  | .case e cs hcs pl, σ, st, hX, hσ => by
    simp only [encode]
    refine MadeOk.placedB (MadeOk.bind (encode_exact e σ st hX hσ) fun xc st1 h1 hxc => ?_)
    obtain ⟨s, c1⟩ := xc
    have he1 := hxc _ (TermTable.Le.refl _)
    have hcl := encodeClauses_exact cs σ s st1 (hX.trans h1) (hσ.le h1) he1.2.1
    rw [encodeClauses_case L gs cs rfl] at hcl
    refine MadeOk.bind (MadeOk.of_map hcl) fun rc st2 h2 hrc => ?_
    obtain ⟨r, c2⟩ := rc
    have hb2 := (hrc _ (TermTable.Le.refl _)).2 r c2 rfl
    refine MadeOk.bind (MadeOk.ofB (B.andT_holds (he1.1.le h2) hb2.1)) fun c st3 h3 hc => MadeOk.pure fun Y hY => ?_
    have hb := (hrc Y (h3.trans hY)).2 r c2 rfl
    have hcY := hc Y hY
    have back := TermTable.Holds.le (h2.trans (h3.trans hY)) (M := M) he1.1.1
    refine ⟨hcY.1, hb.2.1, fun ρ hρ => ?_⟩
    have hsx := hcs.sound (ExprAt.eval D look e ρ)
    have hrel1 : st1.tab.Holds M c1 → Rel M L st1.tab _ (ExprAt.eval D look e ρ) s := (he1.2.2 ρ hρ).1
    have hρ1 := Rels.le h1 hρ
    refine ⟨fun hh => ?_, fun φ hφ => ?_⟩
    · have hh' := (hcY.2 M).1 hh
      exact ((hb.2.2 ρ _ hρ1 (hrel1 (back.1 hh'.1)) hsx).1 hh'.2)
    · have hf1 := (he1.2.2 ρ hρ).2 φ hφ
      have hφ1 := FRels.le h1 hφ
      refine ⟨(hcY.2 M).trans ⟨fun ⟨p1, p2⟩ => ?_, fun ⟨p1, p2⟩ => ?_⟩, fun hh => ?_⟩
      · have q1 := back.1 p1
        exact ⟨hf1.1.1 q1, ((hb.2.2 ρ _ hρ1 (hrel1 q1) hsx).2 φ _ hφ1 (hf1.2 q1)).1.1 p2⟩
      · have q1 := hf1.1.2 p1
        exact ⟨back.2 q1, ((hb.2.2 ρ _ hρ1 (hrel1 q1) hsx).2 φ _ hφ1 (hf1.2 q1)).1.2 p2⟩
      · have hh' := (hcY.2 M).1 hh
        have q1 := back.1 hh'.1
        exact ((hb.2.2 ρ _ hρ1 (hrel1 q1) hsx).2 φ _ hφ1 (hf1.2 q1)).2 hh'.2
theorem encodePatch_exact {Γ : List Ty} {ts : List Ty} : (p : Patch T G Γ ts) → (σ : Codes L Γ) → (st : Interning) →
    X.Le st.tab → Codes.Valid st.tab Γ σ → (d : Nat) → (x : Tm (.dt d)) → (j : Nat) → x.Valid st.tab →
    MadeOk st ((encodePatch L gs p σ d x j).run st) fun Y yc => Y.AllValid yc.1 ∧ yc.2.Valid Y ∧
      ∀ ρ, Rels M L st.tab Γ ρ σ → (Y.Holds M yc.2 → ∀ xs vals, Y.den M x.id = .ctor d 0 vals →
        RelVs L ts xs (vals.drop j) → RelVs L ts (PatchAt.eval D look p ρ xs) (Y.dens M yc.1)) ∧
        ∀ φ, FRels M L st.tab Γ ρ φ σ → (Y.Holds M yc.2 ↔ PatchAt.fits L.count D look gf p ρ φ)
  | .nil, _, _, _, _, _, _, _, _ => MadeOk.pureTT.mono fun Y sc _ h => by
      obtain ⟨sc1, sc2⟩ := sc
      obtain ⟨hc, -, e, htt⟩ := h
      dsimp only at e hc htt ⊢
      subst e
      exact ⟨fun _ h => by simp at h, hc, fun _ _ =>
        ⟨fun _ _ _ _ _ => rfl, fun _ _ => ⟨fun _ => trivial, fun _ => htt M⟩⟩⟩
  | .keep rest, σ, st, hX, hσ, d, x, j, hx => by
    simp only [encodePatch]
    refine MadeOk.bind (encodePatch_exact rest σ st hX hσ d x (j + 1) hx) fun yc st1 h1 hyc => ?_
    obtain ⟨ys, c⟩ := yc
    refine MadeOk.bind (MadeOk.ofB (B.sel_made (k := 0) (j := j) (hx.le h1))) fun y st2 h2 hy =>
      MadeOk.pure fun Y hY => ?_
    obtain ⟨hav, hcv, hrest⟩ := hyc Y (h2.trans hY)
    have hyY := hy Y hY
    refine ⟨fun z hz => ?_, hcv, fun ρ hρ => ⟨fun hh => ?_, (hrest ρ hρ).2⟩⟩
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact hyY.1
      · exact hav z hz
    · rintro ⟨y', xs⟩ vals ev ⟨v, vs, e, hv, hvs⟩
      obtain ⟨hj, hd⟩ := drop_eq_cons e
      obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hj
      refine ⟨_, _, rfl, ?_, (hrest ρ hρ).1 hh xs vals ev (hd ▸ hvs)⟩
      show RelV L _ _ (Y.den M y.id)
      rw [hyY.2 M, ev, SolverModel.sel_self _ hl]
      exact hv
  | @PatchAt.set _ _ _ _ t _ e rest, σ, st, hX, hσ, d, x, j, hx => by
    simp only [encodePatch]
    refine MadeOk.bind (MadeOk.bothB (P := fun Y yc => yc.1.Valid Y ∧ yc.2.Valid Y ∧ ∀ ρ, Rels M L st.tab Γ ρ σ →
        (Y.Holds M yc.2 → RelV L t (ExprAt.eval D look e ρ) (Y.den M yc.1.id)) ∧
        ∀ φ, FRels M L st.tab Γ ρ φ σ → (Y.Holds M yc.2 ↔ (ExprAt.fits L.count D look gf e ρ φ).1))
      (Q := fun Y yc => Y.AllValid yc.1 ∧ yc.2.Valid Y ∧
        ∀ ρ, Rels M L st.tab Γ ρ σ → (Y.Holds M yc.2 → ∀ xs vals, Y.den M x.id = .ctor d 0 vals →
          RelVs L _ xs (vals.drop (j + 1)) → RelVs L _ (PatchAt.eval D look rest ρ xs) (Y.dens M yc.1)) ∧
          ∀ φ, FRels M L st.tab Γ ρ φ σ → (Y.Holds M yc.2 ↔ PatchAt.fits L.count D look gf rest ρ φ))
      (MadeOk.bind (encode_exact e σ st hX hσ) fun sc st1 h1 hsc => ?_)
      fun st' h' => (encodePatch_exact rest σ st' (hX.trans h') (hσ.le h') d x (j + 1) (hx.le h')).mono
        fun _ _ _ h => ⟨h.1, h.2.1, fun ρ hρ => ⟨(h.2.2 ρ (Rels.le h' hρ)).1,
          fun φ hφ => (h.2.2 ρ (Rels.le h' hρ)).2 φ (FRels.le h' hφ)⟩⟩) fun ab st2 h2 hab => ?_
    · obtain ⟨s, c1⟩ := sc
      refine MadeOk.bind (MadeOk.sortedE (hsc _ (TermTable.Le.refl _)).2.1) fun y st2 h2 hy =>
        MadeOk.pure fun Y hY => ?_
      have hyY := hy Y hY
      obtain ⟨hcv, -, he⟩ := hsc Y (h2.trans hY)
      exact ⟨hyY.1, hcv, fun ρ hρ => ⟨fun hh => ((rel_sorted? hyY.2 _).1 ((he ρ hρ).1 hh)).2,
        fun φ hφ => ((he ρ hρ).2 φ hφ).1⟩⟩
    · obtain ⟨⟨y, c1⟩, ⟨ys, c2⟩⟩ := ab
      have hab1 := hab _ (TermTable.Le.refl _)
      refine MadeOk.bind (MadeOk.ofB (B.andT_holds hab1.1.2.1 hab1.2.2.1)) fun c st3 h3 hc =>
        MadeOk.pure fun Y hY => ?_
      obtain ⟨⟨hyv, -, he⟩, ⟨hav, -, hrest⟩⟩ := hab Y (h3.trans hY)
      have hcY := hc Y hY
      refine ⟨fun z hz => ?_, hcY.1, fun ρ hρ => ⟨fun hh => ?_, fun φ hφ => ?_⟩⟩
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact hyv
        · exact hav z hz
      · have hh' := (hcY.2 M).1 hh
        rintro ⟨_, xs⟩ vals ev ⟨v, vs, e', _, hvs⟩
        obtain ⟨-, hd⟩ := drop_eq_cons e'
        exact ⟨_, _, rfl, (he ρ hρ).1 hh'.1, (hrest ρ hρ).1 hh'.2 xs vals ev (hd ▸ hvs)⟩
      · rw [hcY.2 M, ((he ρ hρ).2 φ hφ), (hrest ρ hρ).2 φ hφ]; rfl
theorem encodes_exact {Γ : List Ty} {ts : List Ty} : (es : Exprs T G Γ ts) → (σ : Codes L Γ) → (st : Interning) →
    X.Le st.tab → Codes.Valid st.tab Γ σ →
    MadeOk st ((encodes L gs es σ).run st)
      (EncsClaim M L st.tab · σ (ExprsAt.eval D look es) (ExprsAt.fits L.count D look gf es))
  | .nil, _, _, _, _ => MadeOk.pureTT.mono fun Y sc _ h => by
      obtain ⟨sc1, sc2⟩ := sc
      obtain ⟨hc, -, e, htt⟩ := h
      dsimp only at e hc htt ⊢
      subst e
      exact ⟨hc, trivial, fun _ _ => ⟨fun _ => trivial, fun _ _ => ⟨⟨fun _ => trivial, fun _ => htt M⟩, fun _ => trivial⟩⟩⟩
  | .cons e es, σ, st, hX, hσ => by
    simp only [encodes]
    refine MadeOk.bind (MadeOk.bothB (Q := fun Y => EncsClaim M L st.tab Y σ (ExprsAt.eval D look es)
      (ExprsAt.fits L.count D look gf es)) (encode_exact e σ st hX hσ) fun st' h' =>
      (encodes_exact es σ st' (hX.trans h') (hσ.le h')).mono fun _ _ _ h => EncsClaim.rebase h' h) fun ab st1 h1 hab => ?_
    obtain ⟨⟨s, c1⟩, ⟨ss, c2⟩⟩ := ab
    have hab1 := hab _ (TermTable.Le.refl _)
    refine MadeOk.bind (MadeOk.ofB (B.andT_holds hab1.1.1 hab1.2.1)) fun c st2 h2 hc => MadeOk.pure fun Y hY => ?_
    obtain ⟨⟨_, hv1, he⟩, ⟨_, hv2, hes⟩⟩ := hab Y (h2.trans hY)
    refine ⟨(hc Y hY).1, ⟨hv1, hv2⟩, fun ρ hρ => ⟨fun hh => ?_, fun φ hφ => ⟨?_, fun hh => ?_⟩⟩⟩
    · have hh' := ((hc Y hY).2 M).1 hh
      exact ⟨(he ρ hρ).1 hh'.1, (hes ρ hρ).1 hh'.2⟩
    · rw [(hc Y hY).2 M, ((he ρ hρ).2 φ hφ).1, ((hes ρ hρ).2 φ hφ).1]; rfl
    · have hh' := ((hc Y hY).2 M).1 hh
      exact ⟨((he ρ hρ).2 φ hφ).2 hh'.1, ((hes ρ hρ).2 φ hφ).2 hh'.2⟩
theorem encodeItems_exact {Γ : List Ty} {t : Ty} : (items : Items T G Γ t) → (σ : Codes L Γ) → (st : Interning) →
    X.Le st.tab → Codes.Valid st.tab Γ σ →
    MadeOk st ((encodeItems L gs items σ).run st)
      (ItemsClaim M L st.tab · σ (ItemsAt.eval D look items) (ItemsAt.fits L.count D look gf items))
  | .nil, _, _, _, _ => MadeOk.pureTT.mono fun Y sc _ h => by
      obtain ⟨sc1, sc2⟩ := sc
      obtain ⟨hc, -, e, htt⟩ := h
      dsimp only at e hc htt ⊢
      subst e
      exact ⟨hc, fun _ h => by simp at h, fun _ => rfl, fun _ _ => ⟨fun _ => trivial, fun _ _ => ⟨fun _ => trivial, fun _ => htt M⟩⟩⟩
  | .cons e es, σ, st, hX, hσ => by
    simp only [encodeItems]
    refine MadeOk.bind (MadeOk.bothB (Q := fun Y => ItemsClaim M L st.tab Y σ (ItemsAt.eval D look es)
      (ItemsAt.fits L.count D look gf es)) (encode_exact e σ st hX hσ) fun st' h' =>
      (encodeItems_exact es σ st' (hX.trans h') (hσ.le h')).mono fun _ _ _ h => ItemsClaim.rebase h' h) fun ab st1 h1 hab => ?_
    obtain ⟨⟨s, c1⟩, ⟨ss, c2⟩⟩ := ab
    have hab1 := hab _ (TermTable.Le.refl _)
    refine MadeOk.bind (MadeOk.ofB (B.andT_holds hab1.1.1 hab1.2.1)) fun c st2 h2 hc => MadeOk.pure fun Y hY => ?_
    obtain ⟨⟨_, hv1, he⟩, ⟨_, hv2, hl, hes⟩⟩ := hab Y (h2.trans hY)
    refine ⟨(hc Y hY).1, fun s' hs' => ?_, fun ρ => by simp [ItemsAt.eval, hl ρ], fun ρ hρ => ⟨fun hh => ?_, fun φ hφ => ?_⟩⟩
    · rcases List.mem_cons.1 hs' with rfl | hs'
      · exact hv1
      · exact hv2 s' hs'
    · have hh' := ((hc Y hY).2 M).1 hh
      exact ⟨(he ρ hρ).1 hh'.1, (hes ρ hρ).1 hh'.2⟩
    · rw [(hc Y hY).2 M, ((he ρ hρ).2 φ hφ).1, (hes ρ hρ).2 φ hφ]; rfl
theorem encodeClauses_exact {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : Clauses T G Γ t r sh ne) →
    (σ : Codes L Γ) → (s : Code L t) → (st : Interning) → X.Le st.tab → Codes.Valid st.tab Γ σ →
    Code.Valid st.tab t s → MadeOk st ((encodeClauses L gs cs σ s).run st)
      (ClausesClaim M L st.tab · σ s (ClausesAt.eval D look cs) (ClausesAt.fits L.count D look gf cs))
  | .nil, _, _, _, _, _, _ => by
    simp only [encodeClauses]
    exact MadeOk.pure fun _ _ => ⟨fun _ => rfl, fun _ _ h => nomatch h⟩
  | .cons p body rest, σ, s, st, hX, hσ, hs => by
    simp only [encodeClauses]
    refine MadeOk.bind (MadeOk.bothB
      (P := fun Y (a : Tm .bool × Code L r × Tm .bool) => a.1.Valid Y ∧
        (∀ x, Rel M L st.tab t x s → Y.den M a.1.id = .bool (p.match x).isSome) ∧
        ArmClaim M L st.tab Y p σ s (ExprAt.eval D look body) (ExprAt.fits L.count D look gf body) a.2)
      (Q := fun Y => ClausesClaim M L st.tab Y σ s (ClausesAt.eval D look rest) (ClausesAt.fits L.count D look gf rest)) ?_
      fun st' h' => (encodeClauses_exact rest σ s st' (hX.trans h') (hσ.le h') (hs.le h')).mono
        fun _ _ _ h => ClausesClaim.rebase h' h) fun ab st1 h1 hab => ?_
    · refine MadeOk.bind (encodePat_made (M := M) p s hs) fun mδ st1 h1 hmδ => ?_
      obtain ⟨m, δs⟩ := mδ
      have hp1 := hmδ _ (TermTable.Le.refl _)
      refine MadeOk.bind (encode_exact body (Codes.append δs σ) st1 (hX.trans h1)
        (codes_valid_append hp1.2.1 (hσ.le h1))) fun bc st2 h2 hbc => MadeOk.pure fun Y hY => ?_
      obtain ⟨hmv, -, hpm, -⟩ := hmδ Y (h2.trans hY)
      exact ⟨hmv, fun x hx => (hpm x hx).1, ArmClaim.of_enc h1 (fun x hx => (hp1.2.2.1 x hx).2) hp1.2.2.2.2
        (hbc Y hY)⟩
    obtain ⟨⟨m, vb, cb⟩, o⟩ := ab
    obtain ⟨⟨hmv, -, hcb, hvb, -⟩, -, hrest⟩ := hab _ (TermTable.Le.refl _)
    cases o with
    | none =>
      refine MadeOk.pure fun Y hY => ⟨fun h => (nomatch h), fun v c e => ?_⟩
      cases e
      obtain ⟨⟨-, -, hcbY, hvbY, harm⟩, hnone, -⟩ := hab Y hY
      have hsh := hnone rfl
      refine ⟨hcbY, hvbY, fun ρ x hρ hx hsx => ?_⟩
      cases hpm : p.match x with
      | none => exact absurd (ClausesAt.skip hpm hsx) (by rw [hsh]; simp)
      | some δ =>
        have ha := harm x δ hx hpm ρ hρ
        rw [clauses_eval_some D look p body rest ρ x hsx hpm]
        refine ⟨ha.1, fun φ fx hφ hfx => ?_⟩
        rw [clauses_fits_some D look gf p body rest ρ φ x fx hsx hpm]
        exact ha.2 φ fx hφ hfx
    | some vc =>
      obtain ⟨vr, cr⟩ := vc
      obtain ⟨hcr, hvr, -⟩ := hrest vr cr rfl
      refine MadeOk.bind (MadeOk.needO (ite?_made (T := T) hmv (fun _ h => hvb.sorted h) (fun _ h => hvr.sorted h)))
        fun w st2 h2 hw => ?_
      refine MadeOk.bind (MadeOk.ofB (B.ite_made (hmv.le h2) (hcb.le h2) (hcr.le h2))) fun c st3 h3 hc =>
        MadeOk.pure fun Y hY => ⟨fun h => (nomatch h), fun v c' e => ?_⟩
      cases e
      obtain ⟨hnf, hwv, hwr⟩ := hw Y (h3.trans hY)
      obtain ⟨hcv, hcd⟩ := hc Y hY
      obtain ⟨⟨-, hmY, -, -, harm⟩, -, hrY⟩ := hab Y (h2.trans (h3.trans hY))
      obtain ⟨-, -, hrestY⟩ := hrY vr cr rfl
      refine ⟨hcv, hwv, fun ρ x hρ hx hsx => ?_⟩
      have hm := hmY x hx
      cases hpm : p.match x with
      | some δ =>
        have ha := harm x δ hx hpm ρ hρ
        have hite : Y.Holds M c ↔ Y.Holds M cb := by
          simp only [TermTable.Holds, hcd M, hm, hpm, Option.isSome_some, Val.toBool, ite_true]
        rw [clauses_eval_some D look p body rest ρ x hsx hpm]
        refine ⟨fun hh => hwr M _ ?_, fun φ fx hφ hfx => ?_⟩
        · rw [hm, hpm]; exact ha.1 (hite.1 hh)
        · rw [clauses_fits_some D look gf p body rest ρ φ x fx hsx hpm]
          exact ⟨hite.trans (ha.2 φ fx hφ hfx).1, fun _ => frel_of_notFn hnf _ _ _⟩
      | none =>
        have hr := hrestY ρ x hρ hx (ClausesAt.skip hpm hsx)
        have hite : Y.Holds M c ↔ Y.Holds M cr := by
          simp only [TermTable.Holds, hcd M, hm, hpm, Option.isSome_none, Val.toBool, Bool.false_eq_true, ite_false]
        rw [clauses_eval_none D look p body rest ρ x hsx hpm]
        refine ⟨fun hh => hwr M _ ?_, fun φ fx hφ hfx => ?_⟩
        · rw [hm, hpm]; exact hr.1 (hite.1 hh)
        · rw [clauses_fits_none D look gf p body rest ρ φ x fx hsx hpm]
          exact ⟨hite.trans (hr.2 φ fx hφ hfx).1, fun _ => frel_of_notFn hnf _ _ _⟩
  | .guarded p g body rest, σ, s, st, hX, hσ, hs => by
    simp only [encodeClauses]
    refine MadeOk.bind (MadeOk.bothB
      (P := fun Y (a : Tm .bool × (Code L .bool × Tm .bool) × Code L r × Tm .bool) => a.1.Valid Y ∧
        (∀ x, Rel M L st.tab t x s → Y.den M a.1.id = .bool (p.match x).isSome) ∧
        ArmClaim M L st.tab Y p σ s (ExprAt.eval D look g) (ExprAt.fits L.count D look gf g) a.2.1 ∧
        ArmClaim M L st.tab Y p σ s (ExprAt.eval D look body) (ExprAt.fits L.count D look gf body) a.2.2)
      (Q := fun Y => ClausesClaim M L st.tab Y σ s (ClausesAt.eval D look rest) (ClausesAt.fits L.count D look gf rest)) ?_
      fun st' h' => (encodeClauses_exact rest σ s st' (hX.trans h') (hσ.le h') (hs.le h')).mono
        fun _ _ _ h => ClausesClaim.rebase h' h) fun ab st1 h1 hab => ?_
    · refine MadeOk.bind (encodePat_made (M := M) p s hs) fun mδ st1 h1 hmδ => ?_
      obtain ⟨m, δs⟩ := mδ
      have hp1 := hmδ _ (TermTable.Le.refl _)
      have hσ1 := codes_valid_append hp1.2.1 (hσ.le h1)
      refine MadeOk.bind (MadeOk.bothB (Q := fun Y => EncClaim M L st1.tab Y (Codes.append δs σ)
        (ExprAt.eval D look body) (ExprAt.fits L.count D look gf body))
        (encode_exact g (Codes.append δs σ) st1 (hX.trans h1) hσ1) fun st' h' =>
        (encode_exact body (Codes.append δs σ) st' (hX.trans (h1.trans h')) (hσ1.le h')).mono
          fun _ _ _ h => EncClaim.rebase h' h) fun gb st2 h2 hgb => MadeOk.pure fun Y hY => ?_
      obtain ⟨hmv, -, hpm, -⟩ := hmδ Y (h2.trans hY)
      obtain ⟨hg, hb⟩ := hgb Y hY
      exact ⟨hmv, fun x hx => (hpm x hx).1,
        ArmClaim.of_enc h1 (fun x hx => (hp1.2.2.1 x hx).2) hp1.2.2.2.2 hg,
        ArmClaim.of_enc h1 (fun x hx => (hp1.2.2.1 x hx).2) hp1.2.2.2.2 hb⟩
    obtain ⟨⟨m, ⟨vg, cg⟩, ⟨vb, cb⟩⟩, o⟩ := ab
    obtain ⟨⟨hmv, -, ⟨hcg, hvg, -⟩, ⟨hcb, hvb, -⟩⟩, -, hrest⟩ := hab _ (TermTable.Le.refl _)
    cases o with
    | none =>
      refine MadeOk.bind (MadeOk.ofB (B.andT_holds hcg hcb)) fun c st2 h2 hc =>
        MadeOk.pure fun Y hY => ⟨fun h => (nomatch h), fun v c' e => ?_⟩
      cases e
      obtain ⟨-, hnone, -⟩ := hab Y (h2.trans hY)
      have hsh := hnone rfl
      subst hsh
      refine ⟨(hc Y hY).1, (hvb.le (h2.trans hY)), fun _ _ _ _ hsx => absurd hsx (by simp)⟩
    | some vc =>
      obtain ⟨vr, cr⟩ := vc
      obtain ⟨hcr, hvr, -⟩ := hrest vr cr rfl
      have l2 := hvg vg rfl
      refine MadeOk.bind (MadeOk.ofB (B.and_made hmv l2)) fun a st2 h2 ha => ?_
      have ha2 := ha _ (TermTable.Le.refl _)
      refine MadeOk.bind (MadeOk.needO (ite?_made (T := T) ha2.1 (fun _ h => (hvb.le h2).sorted h)
        (fun _ h => (hvr.le h2).sorted h))) fun w st3 h3 hw => ?_
      have l3 := h2.trans h3
      refine MadeOk.bind (MadeOk.ofB (B.ite_made (l2.le l3) (hcb.le l3) (hcr.le l3))) fun i st4 h4 hi => ?_
      have l4 := l3.trans h4
      refine MadeOk.bind (MadeOk.ofB (B.andT_holds (hcg.le l4) (hi _ (TermTable.Le.refl _)).1)) fun j st5 h5 hj => ?_
      have l5 := l4.trans h5
      refine MadeOk.bind (MadeOk.ofB (B.ite_made (hmv.le l5) (hj _ (TermTable.Le.refl _)).1 (hcr.le l5)))
        fun k st6 h6 hk => MadeOk.pure fun Y hY => ⟨fun h => (nomatch h), fun v c' e => ?_⟩
      cases e
      obtain ⟨hnf, hwv, hwr⟩ := hw Y (h4.trans (h5.trans (h6.trans hY)))
      obtain ⟨hkv, hkd⟩ := hk Y hY
      have hjY := hj Y (h6.trans hY)
      have hiY := hi Y (h5.trans (h6.trans hY))
      have haY := ha Y (h3.trans (h4.trans (h5.trans (h6.trans hY))))
      obtain ⟨⟨-, hmY, harmg, harmb⟩, -, hrY⟩ := hab Y (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans hY)))))
      obtain ⟨-, -, hrestY⟩ := hrY vr cr rfl
      refine ⟨hkv, hwv, fun ρ x hρ hx hsx => ?_⟩
      have hm := hmY x hx
      have hr := hrestY ρ x hρ hx hsx
      cases hpm : p.match x with
      | none =>
        have hite : Y.Holds M k ↔ Y.Holds M cr := by
          simp only [TermTable.Holds, hkd M, hm, hpm, Option.isSome_none, Val.toBool, Bool.false_eq_true, ite_false]
        simp only [ClausesAt.eval, ClausesAt.fits, hpm]
        refine ⟨fun hh => hwr M _ ?_, fun φ fx hφ hfx =>
          ⟨hite.trans (hr.2 φ fx hφ hfx).1, fun _ => frel_of_notFn hnf _ _ _⟩⟩
        simp only [haY.2 M, hm, hpm, Option.isSome_none, Val.toBool, Bool.false_and, Bool.false_eq_true, ite_false]
        exact hr.1 (hite.1 hh)
      | some δ =>
        have hg := harmg.2.2 x δ hx hpm ρ hρ
        have hb := harmb.2.2 x δ hx hpm ρ hρ
        have hvgd : Y.Holds M cg → Y.den M vg.id = .bool (Ty.toBool (ExprAt.eval D look g (Dens.append δ ρ))) :=
          fun h => ((rel_bool _ _).1 (hg.1 h)).2
        have hk' : Y.Holds M k ↔ Y.Holds M cg ∧ Y.Holds M i := by
          rw [← hjY.2 M]
          simp only [TermTable.Holds, hkd M, hm, hpm, Option.isSome_some, Val.toBool, ite_true]
        simp only [ClausesAt.eval, ClausesAt.fits, hpm]
        by_cases hgt : Ty.toBool (ExprAt.eval D look g (Dens.append δ ρ)) = true
        · have hiT : Y.Holds M cg → (Y.Holds M i ↔ Y.Holds M cb) := fun h => by
            simp only [TermTable.Holds, hiY.2 M, hvgd h, Val.toBool, hgt, ite_true]
          simp only [hgt, ite_true]
          refine ⟨fun hh => ?_, fun φ fx hφ hfx => ⟨?_, fun _ => frel_of_notFn hnf _ _ _⟩⟩
          · obtain ⟨p1, p2⟩ := hk'.1 hh
            refine hwr M _ ?_
            simp only [haY.2 M, hm, hpm, hvgd p1, Option.isSome_some, Val.toBool, hgt, Bool.true_and, ite_true]
            exact hb.1 ((hiT p1).1 p2)
          · have hgf := (hg.2 φ fx hφ hfx).1
            have hbf := (hb.2 φ fx hφ hfx).1
            rw [hk']
            exact ⟨fun ⟨p1, p2⟩ => ⟨hgf.1 p1, hbf.1 ((hiT p1).1 p2)⟩,
              fun ⟨q1, q2⟩ => ⟨hgf.2 q1, (hiT (hgf.2 q1)).2 (hbf.2 q2)⟩⟩
        · have hiF : Y.Holds M cg → (Y.Holds M i ↔ Y.Holds M cr) := fun h => by
            simp only [TermTable.Holds, hiY.2 M, hvgd h, Val.toBool, hgt, Bool.false_eq_true, ite_false]
          simp only [hgt, Bool.false_eq_true, ite_false]
          refine ⟨fun hh => ?_, fun φ fx hφ hfx => ⟨?_, fun _ => frel_of_notFn hnf _ _ _⟩⟩
          · obtain ⟨p1, p2⟩ := hk'.1 hh
            refine hwr M _ ?_
            simp only [haY.2 M, hm, hpm, hvgd p1, Option.isSome_some, Val.toBool, hgt, Bool.true_and,
              Bool.false_eq_true, ite_false]
            exact hr.1 ((hiF p1).1 p2)
          · have hgf := (hg.2 φ fx hφ hfx).1
            have hrf := (hr.2 φ fx hφ hfx).1
            rw [hk']
            exact ⟨fun ⟨p1, p2⟩ => ⟨hgf.1 p1, hrf.1 ((hiF p1).1 p2)⟩,
              fun ⟨q1, q2⟩ => ⟨hgf.2 q1, (hiF (hgf.2 q1)).2 (hrf.2 q2)⟩⟩
end

end

section
variable {L : Layout}

theorem isFn_of_termCoded {t : Ty} (h : t.termCoded = true) : t.isFn = false := by
  cases t <;> simp_all [Ty.termCoded, Ty.isFn]

theorem notFn_of_termCoded {ps : List Ty} (h : ps.all Ty.termCoded = true) : ∀ t ∈ ps, t.isFn = false :=
  fun t ht => isFn_of_termCoded (List.all_eq_true.1 h t ht)

end

def _root_.Tazuna.Ir.Fun.appFits (S : Ty → Nat) {ps : List Ty} {r : Ty} (f : Fun T (.fn ps r))
    (xs : (Ty.tuple ps).den0 T) : Prop :=
  ((f.fits S).2 (Ty.up _ f.args_isStructureFree xs) (Fittings.dflt ps)).1

def _root_.Tazuna.Ir.RequestFun.appFits (S : Ty → Nat) {ps : List Ty} {r : Ty} (f : RequestFun T ps r)
    (xs : (Ty.tuple ps).den0 T) : Prop :=
  ((f.fits S).2 (Ty.up _ f.hps xs) (Fittings.dflt ps)).1

section
variable {L : Layout}
open TermTable

/-- The globals' encodings, built in order: in every table after, each claims what `GlobalFitsRel` says. -/
theorem Defs.encode_made : {G : List Ty} → (defs : Defs T G) → (st : Interning) →
    Made st (defs.encode L st) fun X gs => ∀ M, GlobalFitsRel X M L defs.get (defs.fits L.count) gs
  | [], .nil, _ => Made.pure' fun _ _ _ _ v => nomatch v
  | _ :: _, .snoc defs _ body, st => by
    simp only [Defs.encode]
    refine Made.bind' (Defs.encode_made defs st) fun gs st1 _ hgs => ?_
    refine Made.bind' (MadeOk.forall_models fun M => encode_exact (M := M) defs defs.get gs (defs.fits L.count)
      st1.tab (hgs _ (Le.refl _) M) body () st1 (Le.refl _) trivial) fun e st2 h2 he =>
      Made.pure' fun T hT M t v s c sx hv => ?_
    cases v with
    | here =>
      obtain ⟨hc, hs, hr⟩ := he T hT (s, c) hv M
      exact ⟨hc, hs, (hr () trivial).1, ((hr () trivial).2 () trivial).1, ((hr () trivial).2 () trivial).2⟩
    | there v => exact hgs T (h2.trans hT) M t v s c sx hv

/-- A site's body at codes `σ`: in every model, what `encode_exact` claims. -/
theorem _root_.Tazuna.Ir.Site.code_made {Γ : List Ty} {t : Ty} (s : Site T Γ t) {st : Interning} {σ : Codes L Γ}
    (hσ : Codes.Valid st.tab Γ σ) :
    MadeOk st ((s.code L σ).run st) fun Y sc => ∀ M, EncClaim M L st.tab Y σ (ExprAt.eval s.defs s.defs.get s.body)
      (ExprAt.fits L.count s.defs s.defs.get (s.defs.fits L.count) s.body) sc := by
  simp only [Site.code]
  exact MadeOk.bind (MadeOk.ofB (Defs.encode_made s.defs st)) fun gs st1 h1 hgs => MadeOk.forall_models fun M =>
    (encode_exact (M := M) s.defs s.defs.get gs (s.defs.fits L.count) st1.tab (hgs _ (Le.refl _) M) s.body σ st1
      (Le.refl _) (hσ.le h1)).mono fun _ _ _ h => EncClaim.rebase h1 h

/-- A closure's body: built in the table, its condition exact for the closure's fitting, and where it holds, related
to and exact for the closure's value. -/
theorem _root_.Tazuna.Ir.Closure.body_made {t : Ty} (f : Closure T t) (st : Interning) :
    MadeOk st ((f.body L).run st) fun Y sc => sc.2.Valid Y ∧ Code.Valid Y t sc.1 ∧ ∀ M,
      (Y.Holds M sc.2 ↔ (f.fits L.count).1) ∧
      (Y.Holds M sc.2 → Rel M L Y t f.eval sc.1 ∧ FRel M L Y t f.eval (f.fits L.count).2 sc.1) := by
  simp only [Closure.body]
  refine MadeOk.bind (envCodes_made f.Γ f.source.hΓ f.source.hF _ st) fun σ st1 _ hσ => ?_
  have hσ1 := hσ _ (Le.refl _)
  refine (f.source.code_made hσ1.1).mono fun Y sc _ h => ⟨(h SolverModel.arbitrary).1,
    (h SolverModel.arbitrary).2.1, fun M => ?_⟩
  have hm := (h M).2.2 _ (hσ1.2 M)
  have hf := hm.2 _ (frels_of_notFn (notFn_of_holdsFns f.source.hF) _ (Fittings.dflt _) σ)
  exact ⟨hf.1, fun hh => ⟨hm.1 hh, hf.2 hh⟩⟩

/-- What a handler's definition built in `X` means for the closure `f`: its closure's condition is exact for `f`'s
fitting, and where that holds, in a model whose parameters are values related to arguments `xs`, its application
condition is exact for `f`'s at `xs` and, where that holds, its result relates to `f xs`. -/
def _root_.Tazuna.Smt.HandlerDef.Ok {ps : List Ty} {r : Ty} (X : TermTable) (f : Closure T (.fn ps r))
    (d : HandlerDef L ps r) : Prop :=
  d.Built X ∧ ∀ M, (X.Holds M d.fits ↔ (f.fits L.count).1) ∧ (X.Holds M d.fits → ∀ xs vals, RelVs L ps xs vals →
    (X.Holds (M.at vals) d.appFits ↔ ((f.fits L.count).2 xs (Fittings.dflt ps)).1) ∧
    (X.Holds (M.at vals) d.appFits → RelV L r (f.eval xs) (X.den (M.at vals) d.out.id)))

theorem _root_.Tazuna.Smt.HandlerDef.Ok.le {ps : List Ty} {r : Ty} {X X' : TermTable} {f : Closure T (.fn ps r)}
    {d : HandlerDef L ps r} (h : d.Ok X f) (hle : X.Le X') : d.Ok X' f := by
  obtain ⟨hb, hm⟩ := h
  refine ⟨hb.le hle, fun M => ?_⟩
  have e1 := Holds.le hle (M := M) hb.2.1.1
  refine ⟨e1.trans (hm M).1, fun hh xs vals hv => ?_⟩
  have e2 := Holds.le hle (M := M.at vals) hb.2.2.1.1
  obtain ⟨a, b⟩ := (hm M).2 (e1.1 hh) xs vals hv
  exact ⟨e2.trans a, fun h => by rw [den_le hle _ hb.1.1]; exact b (e2.1 h)⟩

/-- A handler's definition: what `HandlerDef.Ok` says, in every table after. -/
theorem _root_.Tazuna.Ir.Closure.define_made {ps : List Ty} {r : Ty} (f : Closure T (.fn ps r))
    (hps : ps.all Ty.termCoded = true) (hr : r.termCoded = true) (st : Interning) :
    MadeOk st ((f.define L hps hr).run st) fun X d => d.Ok X f := by
  simp only [Closure.define]
  refine MadeOk.bind (f.body_made st) fun sc st1 _ hsc => ?_
  obtain ⟨s, c1⟩ := sc
  have hb1 := hsc _ (Le.refl _)
  refine MadeOk.bind (MadeOk.ofB (paramCodes_made (T := T) ps hps 0)) fun pcs st2 h2 hpcs => ?_
  have hp2 := hpcs _ (Le.refl _)
  have hrun := MadeOk.forall_imp (C := fun M : SolverModel => st1.tab.Holds M c1)
    (P := fun M T' sc => (sc.2.Valid T' ∧ Code.Valid T' r sc.1 ∧ ∀ xs, Rels M L st2.tab ps xs pcs →
      T'.Holds M sc.2 → Rel M L T' r (f.eval xs) sc.1) ∧ ∀ xs φs, Rels M L st2.tab ps xs pcs →
      FRels M L st2.tab ps xs φs pcs → (T'.Holds M sc.2 ↔ ((f.fits L.count).2 xs φs).1) ∧
        (T'.Holds M sc.2 → FRel M L T' r (f.eval xs) ((f.fits L.count).2 xs φs).2 sc.1))
    (hb1.2.1 st2 pcs h2 hp2.1) fun M hM => by
      have hrel := ((hb1.2.2 M).2 hM).1
      rw [Rel] at hrel
      exact MadeOk.and (hrel st2 pcs h2 hp2.1) (((hb1.2.2 M).2 hM).2 st2 pcs h2 hp2.1)
  refine MadeOk.bind hrun fun oc st3 h3 hoc => ?_
  obtain ⟨o, c2⟩ := oc
  have ho3 := hoc _ (Le.refl _)
  refine MadeOk.bind (MadeOk.ofB (lastArms_made (L := L) T (ps.map L.sort) (ho3.1.2.sorted (Code.sorted?_eq (h := hr))) ho3.1.1))
    fun A st4 h4 hA => MadeOk.pure fun X hX => ?_
  have l3X := h4.trans hX
  have l1X := h2.trans (h3.trans l3X)
  obtain ⟨⟨hc2, ho⟩, hmo⟩ := hoc X l3X
  obtain ⟨hc1, -, hm1⟩ := hsc X l1X
  refine ⟨⟨ho.sorted (Code.sorted?_eq (h := hr)), hc1, hc2, fun A' e => hA X hX A' e⟩, fun M => ⟨(hm1 M).1,
    fun hh xs vals hv => ?_⟩⟩
  have hM' : st1.tab.Holds (M.at vals) c1 :=
    (Holds.le l1X hb1.1.1).1 ((hm1 (M.at vals)).1.2 ((hm1 M).1.1 hh))
  have hrels := hp2.2 (M.at vals) xs vals (fun j v hj => by rw [Nat.zero_add]; exact SolverModel.at_params M hj) hv
  obtain ⟨⟨-, -, hR⟩, hF⟩ := hmo (M.at vals) hM'
  have hF' := hF xs (Fittings.dflt ps) hrels (frels_of_notFn (notFn_of_termCoded hps) _ _ _)
  exact ⟨hF'.1, fun h => ((rel_sorted (h := hr) _).1 (hR xs hrels h)).2⟩

/-- A call's claim from `HandlerDef.Ok`: where the closure's condition holds, for arguments related to the call's
codes, its application condition is exact for the closure's at them and, where that holds, its result relates to
the closure's. -/
theorem _root_.Tazuna.Smt.HandlerDef.Ok.means {ps : List Ty} {r : Ty} {X S T' : TermTable} {f : Closure T (.fn ps r)}
    {d : HandlerDef L ps r} (hd : d.Ok X f) (hXS : X.Le S) (hST : S.Le T') {cs : Codes L ps}
    (hcs : Codes.Valid S ps cs) {oc : Code L r × Tm .bool}
    (h : CallMeans T' d.hr d.out d.appFits (Codes.sorted ps d.hps cs) oc) :
    ∀ M, X.Holds M d.fits → ∀ xs, Rels M L S ps xs cs →
      (T'.Holds M oc.2 ↔ ((f.fits L.count).2 xs (Fittings.dflt ps)).1) ∧ (T'.Holds M oc.2 → Rel M L T' r (f.eval xs) oc.1) := by
  intro M hh xs hxs
  have hv := rels_sorted (Codes.sorted?_eq ps d.hps cs) xs hxs
  rw [← dens_le hST M hcs.sorted] at hv
  have hm := (hd.le (hXS.trans hST)).2 M
  have hh' : T'.Holds M d.fits := (Holds.le (hXS.trans hST) hd.1.2.1.1).2 hh
  obtain ⟨e1, e2⟩ := (hm.2 hh' xs _ hv)
  have hf : T'.Holds M oc.2 ↔ T'.Holds (M.at (T'.dens M (Codes.sorted ps d.hps cs))) d.appFits := by
    simp only [Holds, (h.2.2 M).2]
  refine ⟨hf.trans e1, fun ho => (rel_sorted (h := d.hr) _).2 ⟨h.1.sorted Code.sorted?_eq, ?_⟩⟩
  rw [(h.2.2 M).1]
  exact e2 (hf.1 ho)

theorem _root_.Tazuna.Smt.HandlerDef.call_exact {ps : List Ty} {r : Ty} {X : TermTable} {f : Closure T (.fn ps r)}
    {d : HandlerDef L ps r} (hd : d.Ok X f) {st : Interning} (hX : X.Le st.tab) {cs : Codes L ps}
    (hcs : Codes.Valid st.tab ps cs) :
    Made st (d.call cs st) fun T' oc => Code.Valid T' r oc.1 ∧ oc.2.Valid T' ∧ ∀ M, X.Holds M d.fits →
      ∀ xs, Rels M L st.tab ps xs cs → (T'.Holds M oc.2 ↔ ((f.fits L.count).2 xs (Fittings.dflt ps)).1) ∧
        (T'.Holds M oc.2 → Rel M L T' r (f.eval xs) oc.1) :=
  (HandlerDef.call_made ((hd.le hX).1) hcs).mono fun _ _ hT h =>
    ⟨h.1, h.2.1, hd.means hX ((HandlerDef.call_made ((hd.le hX).1) hcs).le.trans hT) hcs h⟩

theorem _root_.Tazuna.Smt.HandlerDef.callOpen_exact {ps : List Ty} {r : Ty} {X : TermTable} {f : Closure T (.fn ps r)}
    {d : HandlerDef L ps r} (hd : d.Ok X f) {st : Interning} (hX : X.Le st.tab) {cs : Codes L ps}
    (hcs : Codes.Valid st.tab ps cs) :
    Made st (d.callOpen cs st) fun T' oc => Code.Valid T' r oc.1 ∧ oc.2.Valid T' ∧ ∀ M, X.Holds M d.fits →
      ∀ xs, Rels M L st.tab ps xs cs → (T'.Holds M oc.2 ↔ ((f.fits L.count).2 xs (Fittings.dflt ps)).1) ∧
        (T'.Holds M oc.2 → Rel M L T' r (f.eval xs) oc.1) :=
  (HandlerDef.callOpen_made ((hd.le hX).1) hcs).mono fun _ _ hT h =>
    ⟨h.1, h.2.1, hd.means hX ((HandlerDef.callOpen_made ((hd.le hX).1) hcs).le.trans hT) hcs h⟩

/-- What a site's definition built in `X` means for the site `s`: in a model whose parameters are values related to
an environment `env` and then to arguments `xs`, its environment condition is exact for the closure's fitting at
`env`, and where that holds, its application condition is exact for the closure's at `xs` and, where that holds, its
result relates to the closure's at `xs`. -/
def SiteDef.Ok {Γ ps : List Ty} {r : Ty} (X : TermTable) (s : StructureFreeSite T Γ (.fn ps r))
    (d : SiteDef T L Γ ps r) : Prop :=
  d.Built X ∧ ∀ (M : SolverModel) (env : (Ty.tuple Γ).den0 T) (vs : List Val) (xs : Ty.dens T ps) (ws : List Val),
    RelVs L Γ (Ty.up _ s.hΓ env) vs → RelVs L ps xs ws →
    (X.Holds (M.at (vs ++ ws)) d.fits ↔ ((s.fn env).fits L.count).1) ∧
    (X.Holds (M.at (vs ++ ws)) d.fits →
      (X.Holds (M.at (vs ++ ws)) d.appFits ↔ (((s.fn env).fits L.count).2 xs (Fittings.dflt ps)).1) ∧
      (X.Holds (M.at (vs ++ ws)) d.appFits → RelV L r ((s.fn env).eval xs) (X.den (M.at (vs ++ ws)) d.out.id)))

theorem SiteDef.Ok.le {Γ ps : List Ty} {r : Ty} {X X' : TermTable} {s : StructureFreeSite T Γ (.fn ps r)}
    {d : SiteDef T L Γ ps r} (h : d.Ok X s) (hle : X.Le X') : d.Ok X' s := by
  obtain ⟨hb, hm⟩ := h
  refine ⟨hb.le hle, fun M env vs xs ws hv hw => ?_⟩
  have e1 := Holds.le hle (M := M.at (vs ++ ws)) hb.2.1.1
  have e2 := Holds.le hle (M := M.at (vs ++ ws)) hb.2.2.1
  obtain ⟨a, b⟩ := hm M env vs xs ws hv hw
  exact ⟨e1.trans a, fun h => ⟨e2.trans (b (e1.1 h)).1, fun h' => by
    rw [den_le hle _ hb.1.1]; exact (b (e1.1 h)).2 (e2.1 h')⟩⟩

/-- A site's definition: what `SiteDef.Ok` says, in every table after. -/
theorem _root_.Tazuna.Ir.StructureFreeSite.define_made {Γ ps : List Ty} {r : Ty} (s : StructureFreeSite T Γ (.fn ps r))
    (hps : ps.all Ty.termCoded = true) (hr : r.termCoded = true) (st : Interning) :
    MadeOk st ((s.define L hps hr).run st) fun X d => d.Ok X s := by
  simp only [StructureFreeSite.define]
  refine MadeOk.bind (MadeOk.ofB (paramCodes_made (T := T) Γ (all_termCoded_of_env s.hΓ s.hF) 0))
    fun σ st1 _ hσ => ?_
  have hσ1 := hσ _ (Le.refl _)
  refine MadeOk.bind (s.toSite.code_made hσ1.1) fun fc st2 h2 hfc => ?_
  obtain ⟨f, c1⟩ := fc
  have hf2 := hfc _ (Le.refl _)
  refine MadeOk.bind (MadeOk.ofB (paramCodes_made (T := T) ps hps Γ.length)) fun pcs st3 h3 hpcs => ?_
  have hp3 := hpcs _ (Le.refl _)
  have hrun := MadeOk.forall_imp
    (C := fun i : SolverModel × Ty.dens T Γ => Rels i.1 L st1.tab Γ i.2 σ ∧ st2.tab.Holds i.1 c1)
    (P := fun i T' sc => (sc.2.Valid T' ∧ Code.Valid T' r sc.1 ∧ ∀ xs, Rels i.1 L st3.tab ps xs pcs →
      T'.Holds i.1 sc.2 → Rel i.1 L T' r (ExprAt.eval s.defs s.defs.get s.body i.2 xs) sc.1) ∧
      ∀ xs φs, Rels i.1 L st3.tab ps xs pcs → FRels i.1 L st3.tab ps xs φs pcs →
        (T'.Holds i.1 sc.2 ↔ ((ExprAt.fits L.count s.defs s.defs.get (s.defs.fits L.count) s.body i.2
          (Fittings.dflt Γ)).2 xs φs).1) ∧ (T'.Holds i.1 sc.2 → FRel i.1 L T' r
            (ExprAt.eval s.defs s.defs.get s.body i.2 xs)
            ((ExprAt.fits L.count s.defs s.defs.get (s.defs.fits L.count) s.body i.2 (Fittings.dflt Γ)).2 xs φs).2
            sc.1))
    ((hf2 SolverModel.arbitrary).2.1 st3 pcs h3 hp3.1) fun i ⟨hρ, hc⟩ => by
      have hm := (hf2 i.1).2.2 i.2 hρ
      have hrel := hm.1 hc
      rw [Rel] at hrel
      exact MadeOk.and (hrel st3 pcs h3 hp3.1)
        ((hm.2 _ (frels_of_notFn (notFn_of_holdsFns s.hF) _ _ σ)).2 hc st3 pcs h3 hp3.1)
  refine MadeOk.bind hrun fun oc st4 h4 hoc => ?_
  obtain ⟨o, c2⟩ := oc
  refine MadeOk.pure fun X hX => ?_
  obtain ⟨⟨hc2, ho⟩, hmo⟩ := hoc X hX
  have l2X := h3.trans (h4.trans hX)
  have hm1 := hfc X l2X
  refine ⟨⟨ho.sorted (Code.sorted?_eq (h := hr)), (hm1 SolverModel.arbitrary).1, hc2⟩, fun M env vs xs ws hv hw => ?_⟩
  have hlen := relVs_length _ _ hv
  have hρ := hσ1.2 (M.at (vs ++ ws)) _ vs (fun j v hj => by
    rw [Nat.zero_add]
    exact SolverModel.at_params M (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1]; exact hj))
    hv
  have hrels := hp3.2 (M.at (vs ++ ws)) xs ws (fun j v hj => SolverModel.at_params M (by
    rw [List.getElem?_append_right (by omega), show Γ.length + j - vs.length = j by omega]; exact hj)) hw
  have hm := (hm1 (M.at (vs ++ ws))).2.2 _ hρ
  have hfit := hm.2 _ (frels_of_notFn (notFn_of_holdsFns s.hF) _ (Fittings.dflt Γ) σ)
  refine ⟨hfit.1, fun hh => ?_⟩
  have hc' : st2.tab.Holds (M.at (vs ++ ws)) c1 := (Holds.le l2X (hf2 M).1.1).1 hh
  obtain ⟨⟨-, -, hR⟩, hF⟩ := hmo (M.at (vs ++ ws), Ty.up _ s.hΓ env) ⟨hρ, hc'⟩
  have hF' := hF xs (Fittings.dflt ps) hrels (frels_of_notFn (notFn_of_termCoded hps) _ _ _)
  exact ⟨hF'.1, fun h => ((rel_sorted (h := hr) _).1 (hR xs hrels h)).2⟩

/-- A call's claim from `SiteDef.Ok`: for an environment and arguments related to the call's codes, its environment
condition is exact for the closure's fitting, and where that holds, its application condition for the closure's at
the arguments and, where that holds, its result relates to the closure's. -/
theorem SiteDef.Ok.means {Γ ps : List Ty} {r : Ty} {X S T' : TermTable} {s : StructureFreeSite T Γ (.fn ps r)}
    {d : SiteDef T L Γ ps r} (hd : d.Ok X s) (hXS : X.Le S) (hST : S.Le T') {σ : Codes L Γ}
    (hσ : Codes.Valid S Γ σ) {cs : Codes L ps} (hcs : Codes.Valid S ps cs) {oc : Code L r × Tm .bool × Tm .bool}
    (h : SiteCallMeans T' d.hr d.out d.fits d.appFits (d.args σ cs) oc) :
    ∀ M env, Rels M L S Γ (Ty.up _ s.hΓ env) σ → ∀ xs, Rels M L S ps xs cs →
      (T'.Holds M oc.2.1 ↔ ((s.fn env).fits L.count).1) ∧
      (T'.Holds M oc.2.1 → (T'.Holds M oc.2.2 ↔ (((s.fn env).fits L.count).2 xs (Fittings.dflt ps)).1)) ∧
      (T'.Holds M oc.2.1 → T'.Holds M oc.2.2 → Rel M L T' r ((s.fn env).eval xs) oc.1) := by
  intro M env hρ xs hxs
  have hv := rels_sorted (Codes.sorted?_eq Γ (all_termCoded_of_env d.hΓ d.hF) σ) _ hρ
  have hw := rels_sorted (Codes.sorted?_eq ps d.hps cs) xs hxs
  rw [← dens_le hST M hσ.sorted] at hv
  rw [← dens_le hST M hcs.sorted] at hw
  obtain ⟨e1, e2⟩ := (hd.le (hXS.trans hST)).2 M env _ xs _ hv hw
  have hargs : T'.dens M (d.args σ cs) = T'.dens M (Codes.sorted Γ (all_termCoded_of_env d.hΓ d.hF) σ) ++
      T'.dens M (Codes.sorted ps d.hps cs) := TermTable.dens_append _ _ _ _
  have hf1 : T'.Holds M oc.2.1 ↔ T'.Holds (M.at (T'.dens M (d.args σ cs))) d.fits := by
    simp only [Holds, (h.2.2.2 M).2.1]
  have hf2 : T'.Holds M oc.2.2 ↔ T'.Holds (M.at (T'.dens M (d.args σ cs))) d.appFits := by
    simp only [Holds, (h.2.2.2 M).2.2]
  rw [hargs] at hf1 hf2
  refine ⟨hf1.trans e1, fun h1 => hf2.trans (e2 (hf1.1 h1)).1, fun h1 h2 =>
    (rel_sorted (h := d.hr) _).2 ⟨h.1.sorted Code.sorted?_eq, ?_⟩⟩
  rw [(h.2.2.2 M).1, hargs]
  exact (e2 (hf1.1 h1)).2 (hf2.1 h2)

theorem SiteDef.call_exact {Γ ps : List Ty} {r : Ty} {X : TermTable} {s : StructureFreeSite T Γ (.fn ps r)}
    {d : SiteDef T L Γ ps r} (hd : d.Ok X s) {st : Interning} (hX : X.Le st.tab) {σ : Codes L Γ}
    (hσ : Codes.Valid st.tab Γ σ) {cs : Codes L ps} (hcs : Codes.Valid st.tab ps cs) :
    Made st (d.call σ cs st) fun T' oc => Code.Valid T' r oc.1 ∧ oc.2.1.Valid T' ∧ oc.2.2.Valid T' ∧
      ∀ M env, Rels M L st.tab Γ (Ty.up _ s.hΓ env) σ → ∀ xs, Rels M L st.tab ps xs cs →
        (T'.Holds M oc.2.1 ↔ ((s.fn env).fits L.count).1) ∧
        (T'.Holds M oc.2.1 → (T'.Holds M oc.2.2 ↔ (((s.fn env).fits L.count).2 xs (Fittings.dflt ps)).1)) ∧
        (T'.Holds M oc.2.1 → T'.Holds M oc.2.2 → Rel M L T' r ((s.fn env).eval xs) oc.1) :=
  (SiteDef.call_made (hd.le hX).1 hσ hcs).mono fun _ _ hT h =>
    ⟨h.1, h.2.1, h.2.2.1, hd.means hX ((SiteDef.call_made (hd.le hX).1 hσ hcs).le.trans hT) hσ hcs h⟩

theorem SiteDef.callOpen_exact {Γ ps : List Ty} {r : Ty} {X : TermTable} {s : StructureFreeSite T Γ (.fn ps r)}
    {d : SiteDef T L Γ ps r} (hd : d.Ok X s) {st : Interning} (hX : X.Le st.tab) {σ : Codes L Γ}
    (hσ : Codes.Valid st.tab Γ σ) {cs : Codes L ps} (hcs : Codes.Valid st.tab ps cs) :
    Made st (d.callOpen σ cs st) fun T' oc => Code.Valid T' r oc.1 ∧ oc.2.1.Valid T' ∧ oc.2.2.Valid T' ∧
      ∀ M env, Rels M L st.tab Γ (Ty.up _ s.hΓ env) σ → ∀ xs, Rels M L st.tab ps xs cs →
        (T'.Holds M oc.2.1 ↔ ((s.fn env).fits L.count).1) ∧
        (T'.Holds M oc.2.1 → (T'.Holds M oc.2.2 ↔ (((s.fn env).fits L.count).2 xs (Fittings.dflt ps)).1)) ∧
        (T'.Holds M oc.2.1 → T'.Holds M oc.2.2 → Rel M L T' r ((s.fn env).eval xs) oc.1) :=
  (SiteDef.callOpen_made (hd.le hX).1 hσ hcs).mono fun _ _ hT h =>
    ⟨h.1, h.2.1, h.2.2.1, hd.means hX ((SiteDef.callOpen_made (hd.le hX).1 hσ hcs).le.trans hT) hσ hcs h⟩

end


end Tazuna.Smt
