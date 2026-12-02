import Tazuna.Smt.Wf
import Tazuna.Semantics.Sites

/-! The code of a function a structure value keeps: its source's encoding over the program's definitions, with each
captured value as the constant that embeds it. `Closure.code_rel` (`encode_agrees` at the kept source) proves the code relates to
the function the step applies, so a step encoding built from these codes rests on no assumed relation. -/

namespace Tazuna.Smt

open Tazuna.Ir

section
variable (L : Layout)

/-- The codes of captured values: each one's embedding. A captured collection longer than its type's slots has none:
the slots count literals the step's functions write, not the values they capture. -/
def envCodes : (Γ : List Ty) → Ty.dens Γ → Except EncodeGap (Codes Γ)
  | [], () => .ok ()
  | t :: Γ, (x, xs) => do
    let w ← need (.unencodable (.slots t)) (embedV L t x)
    let c ← need (.unexpected (.function t)) (Code.ofTerm? t w.term)
    pure (c, ← envCodes Γ xs)

/-- The code of a source over the codes of the values it captured. -/
def _root_.Tazuna.Ir.Source.code {Γ : List Ty} {t : Ty} (s : Source Γ t) (σ : Codes Γ) : Enc (Code t) :=
  encode L (s.defs.encode L) s.body σ

/-- A closure record's code and condition: its source's code over the embeddings of the values it captured. -/
def _root_.Tazuna.Ir.Closure.code {t : Ty} (f : Closure t) : Enc (Code t) := do
  let σ ← envCodes L f.Γ (Ty.up _ f.source.hΓ f.env)
  f.source.code L σ

end

section
variable {M : Model} {L : Layout}

theorem envCodes_cons {t : Ty} {Γ : List Ty} {x : t.den} {xs : Ty.dens Γ} {c : Code t} {cs : Codes Γ}
    (h : envCodes L (t :: Γ) (x, xs) = .ok (c, cs)) :
    ∃ w, embedV L t x = some w ∧ Code.ofTerm? t w.term = some c ∧ envCodes L Γ xs = .ok cs := by
  obtain ⟨w, hw, h⟩ := bind_ok.1 h
  obtain ⟨c', hc, h⟩ := bind_ok.1 h
  obtain ⟨cs', hcs, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  exact ⟨w, need_ok.1 hw, need_ok.1 hc, hcs⟩

theorem envCodes_rels : (Γ : List Ty) → (ρ : Ty.dens Γ) → (σ : Codes Γ) → envCodes L Γ ρ = .ok σ → Rels M L Γ ρ σ
  | [], (), (), _ => trivial
  | _ :: Γ, (x, xs), (_, cs), h => by
    obtain ⟨w, hw, hc, hcs⟩ := envCodes_cons h
    exact ⟨(rel_ofTerm hc _).2 (by rw [Val.denote_term M w]; exact embed_rel _ _ _ hw), envCodes_rels Γ xs cs hcs⟩

/-- A source's code over codes of the values it captured denotes the closure record of the source with those values,
wherever its condition holds. -/
theorem _root_.Tazuna.Ir.Source.code_rel {Γ : List Ty} {t : Ty} (s : Source Γ t) {env : (Ty.tuple Γ).den0}
    {σ : Codes Γ} (hσ : Rels M L Γ (Ty.up _ s.hΓ env) σ) {o : Code t} {c : Term} (h : s.code L σ = .ok (o, c))
    (hc : Holds M c) : Rel M L t (Closure.eval ⟨Γ, s, env⟩) o :=
  encode_agrees s.defs s.defs.eval (s.defs.encode L) (Defs.encode_agrees M L s.defs) s.body σ _ hσ o c h hc

/-- The same for a site, as the step applies the kept function written there to data. -/
theorem _root_.Tazuna.Ir.DataSite.code_rel {Γ : List Ty} {t : Ty} (s : DataSite Γ t) {env : (Ty.tuple Γ).den0} {σ : Codes Γ}
    (hσ : Rels M L Γ (Ty.up _ s.hΓ env) σ) {o : Code t} {c : Term} (h : s.code L σ = .ok (o, c)) (hc : Holds M c) :
    Rel M L t (Ty.up _ s.ht (s.fn env).fn) o := by
  rw [Fun.fn, Ty.up_down]; exact s.toSource.code_rel hσ h hc

/-- A closure record's code denotes its meaning, wherever its condition holds. -/
theorem _root_.Tazuna.Ir.Closure.code_rel {t : Ty} (f : Closure t) {s : Code t} {c : Term} (h : f.code L = .ok (s, c))
    (hc : Holds M c) : Smt.Rel M L t f.eval s := by
  obtain ⟨σ, hσ, h⟩ := bind_ok.1 h
  exact f.source.code_rel (envCodes_rels _ _ σ hσ) h hc

/-- The same, for a kept function as the step applies it to data. -/
theorem _root_.Tazuna.Ir.Fun.code_fn {t : Ty} (f : Fun t) {s : Code t} {c : Term}
    (h : f.code L = .ok (s, c)) (hc : Holds M c) : Smt.Rel M L t (Ty.up t f.ht f.fn) s := by
  rw [Fun.fn, Ty.up_down]; exact f.code_rel h hc

/-- A kept function that returns effects, applied to codes of its arguments, yields the code of what it returns:
its effects as their variants of the effect datatype (`encode_agrees` at the kept source). -/
theorem _root_.Tazuna.Ir.EffectFun.code_apply {ps : List Ty} {r : Ty} (f : EffectFun ps r) {s : Code (.fn ps r)}
    {c : Term} (h : f.code L = .ok (s, c)) (hc : Holds M c) (xs : (Ty.tuple ps).den0) (cs : Codes ps)
    (hxs : Rels M L ps (Ty.up _ f.hps xs) cs) {o : Code r} {c' : Term} (ho : s cs = .ok (o, c')) (hc' : Holds M c') :
    Smt.Rel M L r (f.apply xs) o :=
  f.code_rel h hc _ _ hxs o c' ho hc'

end

section
variable (L : Layout)

/-- The codes of a tuple's items, each the selector of its field from `x` of the tuple datatype `d`. -/
def tupleCodes (d : Nat) : (Γ : List Ty) → Term → Nat → Option (Codes Γ)
  | [], _, _ => some ()
  | t :: Γ, x, i => do pure ((← Code.ofTerm? t (.sel d 0 i x)), (← tupleCodes d Γ x (i + 1)))

end

section
variable {M : Model} {L : Layout}

theorem tupleCodes_rels {d : Nat} {x : Term} : (Γ : List Ty) → (pre vals : List Val) → (ρ : Ty.dens Γ) →
    (σ : Codes Γ) → x.denote M = .ctor d 0 (pre ++ vals) → RelVs L Γ ρ vals → tupleCodes d Γ x pre.length = some σ →
    Rels M L Γ ρ σ
  | [], _, _, _, _, _, _, _ => trivial
  | t :: Γ, pre, vals, (y, ys), (c, cs), hx, ⟨w, ws, hv, hw, hws⟩, h => by
    subst hv
    cases hc : Code.ofTerm? t (Term.sel d 0 pre.length x) with
    | none => simp [tupleCodes, hc] at h
    | some c' =>
    cases hcs : tupleCodes d Γ x (pre.length + 1) with
    | none => simp [tupleCodes, hc, hcs] at h
    | some cs' =>
    simp only [tupleCodes, hc, hcs, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨(rel_ofTerm hc _).2 ?_, tupleCodes_rels Γ (pre ++ [w]) ws ys cs (by simpa using hx) hws (by simpa using hcs)⟩
    rw [sel_ctor _ hx]; simpa using hw

end

end Tazuna.Smt
