import Tazuna.Smt.Wf
import Tazuna.Semantics.Sites

/-! The code of a function a structure value keeps: its source's encoding over the program's definitions, with each
captured value as the constant that embeds it. `Closure.code_rel` (`encode_agrees` at the kept source) proves the code relates to
the function the step applies, so a step encoding built from these codes rests on no assumed relation. -/

namespace Tazuna.Smt

open Tazuna.Ir

section
variable (L : Layout)

theorem isDatas_cons {t : Ty} {ts : List Ty} (h : Ty.isDatas (t :: ts) = true) : t.isData = true ∧ Ty.isDatas ts = true :=
  by simpa [Ty.isDatas] using h

theorem holdsFns_cons {t : Ty} {ts : List Ty} (h : Ty.holdsFns (t :: ts) = false) :
    t.holdsFn = false ∧ Ty.holdsFns ts = false := by
  simpa [Ty.holdsFns] using h

/-- Captured values' types hold no function, so none is one. -/
theorem notFn_of_holdsFns : {Γ : List Ty} → Ty.holdsFns Γ = false → ∀ t ∈ Γ, t.isFn = false
  | [], _ => by simp
  | t :: Γ, h => by
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · cases u <;> simp_all [Ty.holdsFns, Ty.holdsFn, Ty.isFn]
    · exact notFn_of_holdsFns (holdsFns_cons h).2 u hu


/-- The codes of captured values: each one's embedding, a term, since no captured value holds a function. The service's
layout gives each captured collection's type its slots (`reachCaps`), so a captured value of a type with a sort embeds
(`envCodes_sound`). -/
def envCodes : (Γ : List Ty) → Ty.isDatas Γ = true → Ty.holdsFns Γ = false → Ty.dens Γ → Except EncodeGap (Codes L Γ)
  | [], _, _, () => .ok ()
  | t :: Γ, hd, hf, (x, xs) => do
    let y ← need (lacks t) (embedT L t x)
    pure (Code.ofSorted t y (Ty.termCoded_of_data (isDatas_cons hd).1 (holdsFns_cons hf).1),
      ← envCodes Γ (isDatas_cons hd).2 (holdsFns_cons hf).2 xs)

/-- The code of a source over the codes of the values it captured. -/
def _root_.Tazuna.Ir.Source.code {Γ : List Ty} {t : Ty} (s : Source Γ t) (σ : Codes L Γ) : Enc (Code L t) :=
  encode L (s.defs.encode L) s.body σ

/-- A closure record's code and condition: its source's code over the embeddings of the values it captured. -/
def _root_.Tazuna.Ir.Closure.code {t : Ty} (f : Closure t) : Enc (Code L t) := do
  let σ ← envCodes L f.Γ f.source.hΓ f.source.hF (Ty.up _ f.source.hΓ f.env)
  f.source.code L σ

end

section
variable {M : Model} {L : Layout}

theorem envCodes_cons {t : Ty} {Γ : List Ty} {hd : Ty.isDatas (t :: Γ) = true} {hf : Ty.holdsFns (t :: Γ) = false}
    {x : t.den} {xs : Ty.dens Γ} {c : Code L t} {cs : Codes L Γ} (h : envCodes L (t :: Γ) hd hf (x, xs) = .ok (c, cs)) :
    ∃ y, embedT L t x = some y ∧ Code.ofSorted? t y = some c ∧
      envCodes L Γ (isDatas_cons hd).2 (holdsFns_cons hf).2 xs = .ok cs := by
  obtain ⟨w, hw, h⟩ := bind_ok.1 h
  obtain ⟨cs', hcs, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  exact ⟨w, need_ok.1 hw, by rw [Code.ofSorted?_eq]; exact Code.ofTerm?_ofSorted, hcs⟩

theorem envCodes_rels : (Γ : List Ty) → (hd : Ty.isDatas Γ = true) → (hf : Ty.holdsFns Γ = false) → (ρ : Ty.dens Γ) →
    (σ : Codes L Γ) → envCodes L Γ hd hf ρ = .ok σ → Rels M L Γ ρ σ
  | [], _, _, (), (), _ => trivial
  | _ :: Γ, _, _, (x, xs), (_, cs), h => by
    obtain ⟨y, hy, hc, hcs⟩ := envCodes_cons h
    obtain ⟨w, hw, hyw⟩ := embedT_denote hy M
    exact ⟨(rel_ofSorted? hc _).2 (by rw [hyw]; exact embed_rel _ _ _ hw), envCodes_rels Γ _ _ xs cs hcs⟩

/-- A source's code over codes of the values it captured denotes the closure record of the source with those values,
wherever its condition holds. -/
theorem _root_.Tazuna.Ir.Source.code_rel {Γ : List Ty} {t : Ty} (s : Source Γ t) {env : (Ty.tuple Γ).den0}
    {σ : Codes L Γ} (hσ : Rels M L Γ (Ty.up _ s.hΓ env) σ) {o : Code L t} {c : TTerm .bool} (h : s.code L σ = .ok (o, c))
    (hc : Holds M c) : Rel M L t (Closure.eval ⟨Γ, s, env⟩) o :=
  encode_agrees s.defs s.defs.eval (s.defs.encode L) (Defs.encode_agrees M L s.defs) s.body σ _ hσ o c h hc

/-- The same for a site, as the step applies the kept function written there to data. -/
theorem _root_.Tazuna.Ir.DataSite.code_rel {Γ : List Ty} {t : Ty} (s : DataSite Γ t) {env : (Ty.tuple Γ).den0} {σ : Codes L Γ}
    (hσ : Rels M L Γ (Ty.up _ s.hΓ env) σ) {o : Code L t} {c : TTerm .bool} (h : s.code L σ = .ok (o, c)) (hc : Holds M c) :
    Rel M L t (Ty.up _ s.ht (s.fn env).fn) o := by
  rw [Fun.fn, Ty.up_down]; exact s.toSource.code_rel hσ h hc

/-- A closure record's code denotes its meaning, wherever its condition holds. -/
theorem _root_.Tazuna.Ir.Closure.code_rel {t : Ty} (f : Closure t) {s : Code L t} {c : TTerm .bool} (h : f.code L = .ok (s, c))
    (hc : Holds M c) : Smt.Rel M L t f.eval s := by
  obtain ⟨σ, hσ, h⟩ := bind_ok.1 h
  exact f.source.code_rel (envCodes_rels _ _ _ _ σ hσ) h hc

/-- The same, for a kept function as the step applies it to data. -/
theorem _root_.Tazuna.Ir.Fun.code_fn {t : Ty} (f : Fun t) {s : Code L t} {c : TTerm .bool}
    (h : f.code L = .ok (s, c)) (hc : Holds M c) : Smt.Rel M L t (Ty.up t f.ht f.fn) s := by
  rw [Fun.fn, Ty.up_down]; exact f.code_rel h hc

/-- A kept function that returns effects, applied to codes of its arguments, yields the code of what it returns:
its effects as their variants of the effect datatype (`encode_agrees` at the kept source). -/
theorem _root_.Tazuna.Ir.EffectFun.code_apply {ps : List Ty} {r : Ty} (f : EffectFun ps r) {s : Code L (.fn ps r)}
    {c : TTerm .bool} (h : f.code L = .ok (s, c)) (hc : Holds M c) (xs : (Ty.tuple ps).den0) (cs : Codes L ps)
    (hxs : Rels M L ps (Ty.up _ f.hps xs) cs) {o : Code L r} {c' : TTerm .bool} (ho : s cs = .ok (o, c')) (hc' : Holds M c') :
    Smt.Rel M L r (f.apply xs) o :=
  f.code_rel h hc _ _ hxs o c' ho hc'

end

section
variable (L : Layout)

variable {L} in
/-- The codes of a tuple's items, each the selector of its field from `x` of the tuple datatype `d`: terms, since the
items, captured values, hold no function. -/
def tupleCodes (d : Nat) : (Γ : List Ty) → Ty.isDatas Γ = true → Ty.holdsFns Γ = false → TTerm (.dt d) → Nat → Codes L Γ
  | [], _, _, _, _ => ()
  | t :: Γ, hd, hf, x, i => (Code.ofSorted t (.sel d 0 i x) (Ty.termCoded_of_data (isDatas_cons hd).1 (holdsFns_cons hf).1),
    tupleCodes d Γ (isDatas_cons hd).2 (holdsFns_cons hf).2 x (i + 1))

end

section
variable {M : Model} {L : Layout}

theorem tupleCodes_rels {d : Nat} {x : TTerm (.dt d)} : (Γ : List Ty) → (hd : Ty.isDatas Γ = true) →
    (hf : Ty.holdsFns Γ = false) → (pre vals : List Val) → (ρ : Ty.dens Γ) → x.raw.denote M = .ctor d 0 (pre ++ vals) →
    RelVs L Γ ρ vals → Rels M L Γ ρ (tupleCodes d Γ hd hf x pre.length)
  | [], _, _, _, _, _, _, _ => trivial
  | t :: Γ, hd, hf, pre, vals, (y, ys), hx, ⟨w, ws, hv, hw, hws⟩ => by
    subst hv
    refine ⟨(rel_ofTerm Code.ofTerm?_ofSorted _).2 ?_, ?_⟩
    · simp only [TTerm.sel]; rw [sel_ctor _ hx]; simpa using hw
    · have := tupleCodes_rels Γ (isDatas_cons hd).2 (holdsFns_cons hf).2 (pre ++ [w]) ws ys (by simpa using hx) hws
      simpa using this

end

end Tazuna.Smt
