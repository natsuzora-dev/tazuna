import Tazuna.Smt.EncodePrim

/-! `encode_agrees`: in every model where the encoding's condition holds and whose variables denote the values
of the expression's variables, a code denotes what `eval` computes. It holds for every model, so no answer of the
solver can rest on a value SMT-LIB leaves open, such as dividing by zero or a selector on another constructor. -/

namespace Tazuna.Smt

open Tazuna.Ir


theorem encodeClauses_none {L : Layout} {G : List Ty} {gs : Encs L G} {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    (cs : Clauses G Γ t r sh ne) → (σ : Codes L Γ) → (s : Code L t) → encodeClauses L gs cs σ s = .ok none → sh = []
  | .nil, _, _, _ => rfl
  | .cons p body rest, σ, s, h => by
    unfold encodeClauses at h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨o, _, h⟩ := bind_ok.1 h
    cases o with
    | none => cases h
    | some vc => obtain ⟨_, _, h⟩ := bind_ok.1 h; cases h
  | .guarded p g body rest, σ, s, h => by
    unfold encodeClauses at h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨o, _, h⟩ := bind_ok.1 h
    cases o with
    | none => cases h
    | some vc => obtain ⟨_, _, h⟩ := bind_ok.1 h; cases h

/-- The globals' codes relate to their values. -/
def GRel (M : Model) (L : Layout) {G : List Ty} (g : Ty.dens G) (gs : Encs L G) : Prop :=
  ∀ (t : Ty) (v : Var G t) s c, v.enc gs = .ok (s, c) → Holds M c → Rel M L t (v.get g) s

section
variable {M : Model} {L : Layout} {G : List Ty} (D : Defs G) (g : Ty.dens G) (gs : Encs L G) (hg : GRel M L g gs)
include hg

set_option linter.unusedSectionVars false

mutual
/-- `encode_agrees`: wherever its condition holds, an expression's code denotes the value `eval` computes, in every model whose
variables denote the values of the expression's variables. -/
theorem encode_agrees {Γ : List Ty} {t : Ty} : (e : Expr G Γ t) → (σ : Codes L Γ) → (ρ : Ty.dens Γ) →
    Rels M L Γ ρ σ → (s : Code L t) → (c : TTerm .bool) → encode L gs e σ = .ok (s, c) → Holds M c →
    Rel M L t (e.eval D g ρ) s
  | .int n, _, _, _, s, c, h, _ => by cases h; simp [Rel, RelV, RelWith, ExprAt.eval, Term.denote]
  | .str lit, _, _, _, s, c, h, _ => by
    simp only [encode] at h; cases h; simp [Rel, RelV, RelWith, ExprAt.eval, Term.denote]
  | .bool b, _, _, _, s, c, h, _ => by
    simp only [encode] at h; cases h; simp [Rel, RelV, RelWith, ExprAt.eval, Term.denote, Ty.ofBool]
  | .var v, σ, ρ, hσ, s, c, h, _ => by cases h; exact var_rel v ρ σ hσ
  | .global v, _, _, _, s, c, h, hc => hg _ v s c h hc
  | @ExprAt.ctor _ _ _ i args vs v es, σ, ρ, hσ, s, c, h, hc => by
    simp only [encode] at h
    obtain ⟨⟨ss, c1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨fs, h2, h⟩ := bind_ok.1 h
    obtain ⟨t', h3, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    have hr := encodes_agrees es σ ρ hσ ss _ h1 hc
    exact adtCtor_rel v fs _ h3 _ (rels_sorted (need_ok.1 h2) _ hr)
  | @ExprAt.field _ _ _ i args vs ft _ k hk e, σ, ρ, hσ, s, c, h, hc => by
    simp only [encode] at h
    obtain ⟨⟨x, c1⟩, h1, h⟩ := bind_ok.1 h
    have hx := encode_agrees e σ ρ hσ x c1 h1
    simp only at h
    split at h
    · rename_i d n hf
      obtain ⟨r, h2, h⟩ := bind_ok.1 h
      cases pure_ok.1 h
      obtain ⟨d', n', hf', hr⟩ := hx hc
      obtain rfl := find_det hf hf'
      refine (rel_ofTerm ((Code.ofSorted?_eq _ _).symm.trans (need_ok.1 h2)) _).2 ?_
      obtain ⟨vals, ev, hv⟩ := relAlts_view d 0 vs _ _ hr
      have hlt := (Alts.view (e.eval D g ρ)).1.isLt
      rw [fieldT_denote d k _ _ vals (by simpa [Found.view, TTerm.cast] using ev) 0 (vs.length - 1) (by omega) (by omega)]
      exact relVs_field _ _ hv k _
    · cases h
  | @ExprAt.index _ _ _ ts e k, σ, ρ, hσ, s, c, h, hc => by
    simp only [encode] at h
    obtain ⟨⟨x, c1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨⟨d, n, hf⟩, -, h⟩ := bind_ok.1 h
    obtain ⟨r, h3, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    obtain ⟨d', n', vals, hf', ev, hv⟩ := encode_agrees e σ ρ hσ x c1 h1 hc
    obtain rfl := find_det hf hf'
    refine (rel_ofTerm ((Code.ofSorted?_eq _ _).symm.trans (need_ok.1 h3)) _).2 ?_
    simp only [TTerm.sel, Found.view, TTerm.cast, Term.denote, ev, and_self, ite_true]
    exact relVs_get _ _ hv k
  | @ExprAt.update _ _ _ i args fs e p, σ, ρ, hσ, s, c, h, hc => by
    simp only [encode] at h
    obtain ⟨⟨x, c1⟩, h1, h⟩ := bind_ok.1 h
    have hx := encode_agrees e σ ρ hσ x c1 h1
    have hpa := encodePatch_agrees p σ ρ hσ
    simp only at h
    split at h
    · rename_i d n hf
      obtain ⟨⟨ys, c2⟩, h2, h⟩ := bind_ok.1 h
      cases pure_ok.1 h
      obtain ⟨hc1, hc2⟩ := (holds_andT _ _).1 hc
      obtain ⟨d', n', hf', hr⟩ := hx hc1
      obtain rfl := find_det hf hf'
      refine ⟨d, n, hf, ?_⟩
      simp only [ExprAt.eval]
      generalize e.eval D g ρ = y at hr
      rcases y with y | e'
      · obtain ⟨vals, ev, hv⟩ := hr
        have hl := relVs_length _ _ hv
        have hp := hpa d _ 0 ys c2 h2 hc2 y (by
          have := denotes_sels M d 0 (TTerm.raw x) vals ev
          rw [hl] at this; simpa using this ▸ hv)
        simp only [TTerm.ofFound, TTerm.cast, TTerm.ctor, Term.denote]
        exact relAlts_inj d 0 (vs := [fs]) ⟨0, by simp⟩ _ _ hp
      · exact nomatch e'
    · cases h
  | .call f args, σ, ρ, hσ, s, c, h, hc => by
    simp only [encode] at h
    obtain ⟨⟨sf, c1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨⟨ss, c2⟩, h2, h⟩ := bind_ok.1 h
    obtain ⟨⟨r, c3⟩, h3, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    obtain ⟨hc1, hc'⟩ := (holds_andT _ _).1 hc
    obtain ⟨hc2, hc3⟩ := (holds_andT _ _).1 hc'
    exact encode_agrees f σ ρ hσ sf c1 h1 hc1 _ _ (rels_share (encodes_agrees args σ ρ hσ ss c2 h2 hc2)) _ c3 h3 hc3
  | .lam body, σ, ρ, hσ, s, c, h, _ => by
    cases h
    intro xs ss hxs r c' hr hc'
    exact encode_agrees body (Codes.append ss σ) (Dens.append xs ρ) (rels_append _ _ _ _ hxs hσ) r c' hr hc'
  | .let_ e body, σ, ρ, hσ, s, c, h, hc => by
    simp only [encode] at h
    obtain ⟨⟨x, c1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨⟨r, c2⟩, h2, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    obtain ⟨hc1, hc2⟩ := (holds_andT _ _).1 hc
    exact encode_agrees body _ (e.eval D g ρ, ρ) ⟨rel_share (encode_agrees e σ ρ hσ x c1 h1 hc1), hσ⟩ _ c2 h2 hc2
  | .case e cs hx, σ, ρ, hσ, s, c, h, hc => by
    simp only [encode] at h
    obtain ⟨⟨x, c1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨⟨r, c2⟩, h2, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    obtain ⟨hc1, hc2⟩ := (holds_andT _ _).1 hc
    exact encodeClauses_agrees cs σ ρ hσ _ _ (rel_share (encode_agrees e σ ρ hσ x c1 h1 hc1)) _ _ c2
      (by rw [encodeClauses_case (cs := cs) (h := rfl), h2]; rfl) hc2
  | @ExprAt.list _ _ _ t items, σ, ρ, hσ, s, c, h, hc => by
    obtain ⟨⟨ss, c1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨ts, h2, h⟩ := bind_ok.1 h
    obtain ⟨⟨r, c2⟩, h3, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    obtain ⟨hc1, hc2⟩ := (holds_andT _ _).1 hc
    exact listOf_rel (items_terms (encodeItems_agrees items σ ρ hσ ss c1 h1 hc1) (mapM_ok _ ss ts h2)) h3 hc2
  | @ExprAt.tuple _ _ _ ts es, σ, ρ, hσ, s, c, h, hc => by
    simp only [encode] at h
    obtain ⟨⟨ss, c1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨fs, h2, h⟩ := bind_ok.1 h
    obtain ⟨⟨d, n, hf⟩, -, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    exact ⟨d, n, _, hf, rfl, rels_sorted (need_ok.1 h2) _ (encodes_agrees es σ ρ hσ ss _ h1 hc)⟩
  | .bin op l r, σ, ρ, hσ, s, c, h, hc => by
    simp only [encode] at h
    obtain ⟨⟨x, c1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨⟨y, c2⟩, h2, h⟩ := bind_ok.1 h
    obtain ⟨z, h3, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    obtain ⟨hc1, hc2⟩ := (holds_andT _ _).1 hc
    exact encodeBin_agrees op x y _ _ (encode_agrees l σ ρ hσ x c1 h1 hc1) (encode_agrees r σ ρ hσ y c2 h2 hc2) _ h3
  | .not e, σ, ρ, hσ, s, c, h, hc => by
    simp only [encode] at h
    obtain ⟨⟨x, c1⟩, h1, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    have := (rel_bool _ _).1 (encode_agrees e σ ρ hσ x _ h1 hc)
    refine (rel_bool _ _).2 ?_
    simp only [ExprAt.eval, TTerm.not, Term.denote, this, Val.toBool, toBool_ofBool]
  | .neg e, σ, ρ, hσ, s, c, h, hc => by
    simp only [encode] at h
    obtain ⟨⟨x, c1⟩, h1, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    have := encode_agrees e σ ρ hσ x _ h1 hc
    simp only [Rel, RelV, RelWith] at this ⊢
    simp [ExprAt.eval, Term.denote, this, Val.toInt]; omega
  | .prim p args hp, _, _, _, s, c, h, _ => by
    simp only [encode] at h
    obtain ⟨r, h1, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    exact primCode_agrees p args hp _ h1
  | @ExprAt.close _ _ _ Γ' _ _ env hΓ hF _ _, σ, ρ, hσ, s, c, h, hc => by
    simp only [encode] at h
    obtain ⟨⟨ss, c1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨ts, h2, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    have hv := rels_sorted (need_ok.1 h2) _ (encodes_agrees env σ ρ hσ ss c1 h1 hc)
    exact ⟨rfl, rfl, relVs_up Γ' hΓ _ _ (by erw [Ty.up_down]; exact hv)⟩
  | .closeEffect .., _, _, _, _, _, h, _ => by simp only [encode] at h; cases h
theorem encodes_agrees {Γ : List Ty} {ts : List Ty} : (es : Exprs G Γ ts) → (σ : Codes L Γ) → (ρ : Ty.dens Γ) →
    Rels M L Γ ρ σ → (ss : Codes L ts) → (c : TTerm .bool) → encodes L gs es σ = .ok (ss, c) → Holds M c →
    Rels M L ts (ExprsAt.eval D g es ρ) ss
  | .nil, _, _, _, _, _, _, _ => trivial
  | .cons e es, σ, ρ, hσ, ss, c, h, hc => by
    simp only [encodes] at h
    obtain ⟨⟨x, c1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨⟨xs, c2⟩, h2, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    obtain ⟨hc1, hc2⟩ := (holds_andT _ _).1 hc
    exact ⟨encode_agrees e σ ρ hσ x c1 h1 hc1, encodes_agrees es σ ρ hσ xs c2 h2 hc2⟩
theorem encodeItems_agrees {Γ : List Ty} {t : Ty} : (items : Items G Γ t) → (σ : Codes L Γ) → (ρ : Ty.dens Γ) →
    Rels M L Γ ρ σ → (ss : List (Code L t)) → (c : TTerm .bool) → encodeItems L gs items σ = .ok (ss, c) → Holds M c →
    Forall2 (Rel M L t) (ItemsAt.eval D g items ρ) ss
  | .nil, _, _, _, ss, c, h, _ => by cases h; trivial
  | .cons e es, σ, ρ, hσ, ss, c, h, hc => by
    simp only [encodeItems] at h
    obtain ⟨⟨x, c1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨⟨xs, c2⟩, h2, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    obtain ⟨hc1, hc2⟩ := (holds_andT _ _).1 hc
    exact ⟨encode_agrees e σ ρ hσ x c1 h1 hc1, encodeItems_agrees es σ ρ hσ xs c2 h2 hc2⟩
theorem encodePatch_agrees {Γ : List Ty} {ts : List Ty} : (p : Patch G Γ ts) → (σ : Codes L Γ) → (ρ : Ty.dens Γ) →
    Rels M L Γ ρ σ → (d : Nat) → (x : TTerm (.dt d)) → (j : Nat) → (ys : List (Σ s, TTerm s)) → (c : TTerm .bool) →
    encodePatch L gs p σ d x j = .ok (ys, c) → Holds M c → (xs : Ty.dens ts) →
    RelVs L ts xs (Term.denotes M ((List.range ts.length).map fun i => Term.sel d 0 (j + i) x.raw)) →
    RelVs L ts (PatchAt.eval D g p ρ xs) (Term.denotes M (ys.map (·.2.raw)))
  | .nil, _, _, _, _, _, _, ys, c, h, _, (), _ => by cases h; rfl
  | .keep rest, σ, ρ, hσ, d, x, j, ys, c, h, hc, (y, xs), hk => by
    simp only [encodePatch] at h
    obtain ⟨⟨zs, c1⟩, h1, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    obtain ⟨v, vs, e, hv, hvs⟩ := hk
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, Term.denotes,
      List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨_, _, rfl, by simpa using hv, encodePatch_agrees rest σ ρ hσ d x (j + 1) zs _ h1 hc xs ?_⟩
    have : (fun i => Term.sel d 0 (j + 1 + i) x.raw) = ((fun i => Term.sel d 0 (j + i) x.raw) ∘ Nat.succ) := by
      funext i; simp only [Function.comp]; congr 1; omega
    rw [this]; exact hvs
  | .set e rest, σ, ρ, hσ, d, x, j, ys, c, h, hc, (y, xs), hk => by
    simp only [encodePatch] at h
    obtain ⟨⟨s, c1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨y, h2, h⟩ := bind_ok.1 h
    obtain ⟨⟨zs, c2⟩, h3, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    obtain ⟨hc1, hc2⟩ := (holds_andT _ _).1 hc
    obtain ⟨v, vs, e', hv, hvs⟩ := hk
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, Term.denotes,
      List.cons.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    refine ⟨_, _, rfl, (rel_term (Code.sorted?_raw (need_ok.1 h2)) _).1 (encode_agrees e σ ρ hσ s c1 h1 hc1),
      encodePatch_agrees rest σ ρ hσ d x (j + 1) zs c2 h3 hc2 xs ?_⟩
    have : (fun i => Term.sel d 0 (j + 1 + i) x.raw) = ((fun i => Term.sel d 0 (j + i) x.raw) ∘ Nat.succ) := by
      funext i; simp only [Function.comp]; congr 1; omega
    rw [this]; exact hvs
theorem encodeClauses_agrees {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : Clauses G Γ t r sh ne) →
    (σ : Codes L Γ) → (ρ : Ty.dens Γ) → Rels M L Γ ρ σ → (s : Code L t) → (x : t.den) → Rel M L t x s →
    (hx : ∃ s ∈ sh, Shape.Matches t s x) → (v : Code L r) → (c : TTerm .bool) →
    encodeClauses L gs cs σ s = .ok (some (v, c)) → Holds M c → Rel M L r (ClausesAt.eval D g cs ρ x hx) v
  | .nil, _, _, _, _, _, _, _, _, _, h, _ => by cases h
  | .cons p body rest, σ, ρ, hσ, s, x, hs, hx, v, c, h, hc => by
    simp only [encodeClauses] at h
    obtain ⟨⟨m, δs⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨⟨vb, cb⟩, h2, h⟩ := bind_ok.1 h
    obtain ⟨o, h3, h⟩ := bind_ok.1 h
    obtain ⟨hm, hδ⟩ := encodePat_agrees p x s hs m δs h1
    simp only [ClausesAt.eval]
    split
    · rename_i δ hpm
      have hb := encode_agrees body (Codes.append δs σ) (Dens.append δ ρ) (rels_append _ _ _ _ (hδ δ hpm) hσ) vb cb h2
      rw [hpm] at hm
      cases o with
      | none => cases pure_ok.1 h; exact hb hc
      | some vc =>
        obtain ⟨vr, cr⟩ := vc
        obtain ⟨w, h4, h⟩ := bind_ok.1 h
        cases pure_ok.1 h
        have hcb : Holds M cb := by simpa [-TTerm.ite, holds_ite, hm, Val.toBool] using hc
        refine rel_ite? (need_ok.1 h4) _ ?_
        simp only [hm, Val.toBool, Option.isSome_some, ite_true]
        exact hb hcb
    · rename_i hpm
      rw [hpm] at hm
      cases o with
      | none => exact absurd (ClausesAt.skip hpm hx) (by rw [encodeClauses_none rest σ s h3]; simp)
      | some vc =>
        obtain ⟨vr, cr⟩ := vc
        obtain ⟨w, h4, h⟩ := bind_ok.1 h
        cases pure_ok.1 h
        refine rel_ite? (need_ok.1 h4) _ ?_
        have hcr : Holds M cr := by simpa [-TTerm.ite, holds_ite, hm, Val.toBool] using hc
        simpa [hm, Val.toBool] using encodeClauses_agrees rest σ ρ hσ s x hs _ vr cr h3 hcr
  | .guarded p guard body rest, σ, ρ, hσ, s, x, hs, hx, v, c, h, hc => by
    simp only [encodeClauses] at h
    obtain ⟨⟨m, δs⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨⟨vg, cg⟩, h2, h⟩ := bind_ok.1 h
    obtain ⟨⟨vb, cb⟩, h3, h⟩ := bind_ok.1 h
    obtain ⟨o, h4, h⟩ := bind_ok.1 h
    obtain ⟨hm, hδ⟩ := encodePat_agrees p x s hs m δs h1
    simp only [ClausesAt.eval]
    split
    · rename_i δ hpm
      have hr := rels_append _ _ _ _ (hδ δ hpm) hσ
      have hgd := encode_agrees guard (Codes.append δs σ) (Dens.append δ ρ) hr vg cg h2
      have hb := encode_agrees body (Codes.append δs σ) (Dens.append δ ρ) hr vb cb h3
      rw [hpm] at hm
      cases o with
      | none =>
        cases pure_ok.1 h
        obtain ⟨hcg, hcb⟩ := (holds_andT _ _).1 hc
        split
        · exact hb hcb
        · exact absurd hx (by rw [encodeClauses_none rest σ s h4]; simp)
      | some vc =>
        obtain ⟨vr, cr⟩ := vc
        obtain ⟨w, h5, h⟩ := bind_ok.1 h
        cases pure_ok.1 h
        have hc' : Holds M (andT cg (.ite vg cb cr)) := by simpa [-TTerm.ite, holds_ite, hm, Val.toBool] using hc
        obtain ⟨hcg, hci⟩ := (holds_andT _ _).1 hc'
        have hvg := (rel_bool _ _).1 (hgd hcg)
        refine rel_ite? (need_ok.1 h5) _ ?_
        simp only [TTerm.and, Term.denote, hm, hvg, Val.toBool, Option.isSome_some, Bool.true_and]
        split
        · rename_i hgt
          have := (holds_ite _ _ _).1 hci
          rw [hvg] at this
          exact hb (by simpa [Val.toBool, hgt] using this)
        · rename_i hgt
          have := (holds_ite _ _ _).1 hci
          rw [hvg] at this
          exact encodeClauses_agrees rest σ ρ hσ s x hs hx vr cr h4 (by simpa [Val.toBool, hgt] using this)
    · rename_i hpm
      rw [hpm] at hm
      cases o with
      | none => exact absurd hx (by rw [encodeClauses_none rest σ s h4]; simp)
      | some vc =>
        obtain ⟨vr, cr⟩ := vc
        obtain ⟨w, h5, h⟩ := bind_ok.1 h
        cases pure_ok.1 h
        refine rel_ite? (need_ok.1 h5) _ ?_
        have hcr : Holds M cr := by simpa [-TTerm.ite, holds_ite, hm, Val.toBool] using hc
        simpa [Term.denote, hm, Val.toBool] using encodeClauses_agrees rest σ ρ hσ s x hs hx vr cr h4 hcr
end

end

/-- Every global's code relates to its value, so `encode_agrees` holds for every program's expressions. -/
theorem Defs.encode_agrees (M : Model) (L : Layout) : {G : List Ty} → (defs : Defs G) →
    GRel M L defs.eval (defs.encode L)
  | [], .nil => fun _ v => nomatch v
  | _ :: _, .snoc defs u body => by
    intro t v s c h hc
    cases v with
    | here =>
      rw [show Var.here.enc (Defs.encode L (defs.snoc u body)) = (if u.outsideSteps = true then
          .error (.unencodable (.unsortable u)) else Smt.encode L (defs.encode L) body ()) from rfl] at h
      split at h
      · cases h
      · exact Smt.encode_agrees defs _ _ (Defs.encode_agrees M L defs) body () () trivial s c h hc
    | there v => exact Defs.encode_agrees M L defs t v s c h hc
end Tazuna.Smt
