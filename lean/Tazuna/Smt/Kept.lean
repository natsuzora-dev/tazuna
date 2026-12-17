import Tazuna.Smt.Wf
import Tazuna.Smt.Memo
import Tazuna.Semantics.Sites

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable (L : Layout)

theorem isStructureFrees_cons {t : Ty} {ts : List Ty} (h : Ty.isStructureFrees T (t :: ts) = true) : t.isStructureFree T = true ∧ Ty.isStructureFrees T ts = true :=
  by simpa using h

theorem holdsFns_cons {t : Ty} {ts : List Ty} (h : Ty.holdsFns T (t :: ts) = false) :
    t.holdsFn T = false ∧ Ty.holdsFns T ts = false := by
  simpa using h

theorem notFn_of_holdsFns : {Γ : List Ty} → Ty.holdsFns T Γ = false → ∀ t ∈ Γ, t.isFn = false
  | [], _ => by simp
  | t :: Γ, h => by
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · cases u <;> simp_all [Ty.isFn]
    · exact notFn_of_holdsFns (holdsFns_cons h).2 u hu


def envCodes : (Γ : List Ty) → Ty.isStructureFrees T Γ = true → Ty.holdsFns T Γ = false → Ty.dens T Γ → Except EncodeGap (Codes L Γ)
  | [], _, _, () => .ok ()
  | t :: Γ, hd, hf, (x, xs) => do
    let y ← need (lacks T t) (embedT L t x)
    pure (Code.ofSorted t y (Ty.termCoded_of_isStructureFree (isStructureFrees_cons hd).1 (holdsFns_cons hf).1),
      ← envCodes Γ (isStructureFrees_cons hd).2 (holdsFns_cons hf).2 xs)

def _root_.Tazuna.Ir.Site.code {Γ : List Ty} {t : Ty} (s : Site T Γ t) (σ : Codes L Γ) : Enc (Code L t) :=
  encode L (s.defs.encode L) s.body σ

theorem all_termCoded_cons {t : Ty} {ts : List Ty} (h : (t :: ts).all Ty.termCoded = true) :
    t.termCoded = true ∧ ts.all Ty.termCoded = true := by
  simpa using h

variable {L} in
/-- The codes of a definition's parameters: the `i`-th is `.param i`. -/
def paramCodes : (ps : List Ty) → ps.all Ty.termCoded = true → Nat → Codes L ps
  | [], _, _ => ()
  | t :: ts, h, i => (Code.ofSorted t (.param i) (all_termCoded_cons h).1, paramCodes ts (all_termCoded_cons h).2 (i + 1))

variable {L} in
/-- The arguments of a call: each code as the one term of its sort. -/
def Codes.sorted : (ps : List Ty) → ps.all Ty.termCoded = true → Codes L ps → List (Σ s, Term s)
  | [], _, () => []
  | t :: ts, h, (c, cs) => ⟨L.sort t, Code.sorted t c (all_termCoded_cons h).1⟩ :: Codes.sorted ts (all_termCoded_cons h).2 cs

/-- The condition a call fits the bounds under: a constant stays a constant. -/
def callFits (c : Term .bool) (args : List (Σ s, Term s)) : Term .bool :=
  match c with
  | .bool b => .bool b
  | c => .call c args

variable {L} in
/-- A function whose parameters and result are each one term, encoded once at its parameters and called at each use: the
script defines its body and its fitting condition once, however often the question applies it. -/
def Code.define : (t : Ty) → Code L t → Code L t
  | .fn ps r, s =>
    if h : r.termCoded = true ∧ ps.all Ty.termCoded = true then
      let body := s (paramCodes ps h.2 0)
      fun xs => body.map fun (o, c) =>
        let args := Codes.sorted ps h.2 xs
        (Code.ofSorted r (.call (Code.sorted r o h.1).unshared args) h.1, callFits c args)
    else s
  | _, s => s

def _root_.Tazuna.Ir.Closure.code {t : Ty} (f : Closure T t) : Enc (Code L t) := do
  let σ ← envCodes (T := T) L f.Γ f.source.hΓ f.source.hF (Ty.up _ f.source.hΓ f.env)
  let (s, c) ← f.source.code L σ
  pure (Code.define t s, c)

theorem all_termCoded_of_env : {Γ : List Ty} → Ty.isStructureFrees T Γ = true → Ty.holdsFns T Γ = false →
    Γ.all Ty.termCoded = true
  | [], _, _ => rfl
  | _ :: _, hd, hf => by
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨Ty.termCoded_of_isStructureFree (isStructureFrees_cons hd).1 (holdsFns_cons hf).1,
      all_termCoded_of_env (isStructureFrees_cons hd).2 (holdsFns_cons hf).2⟩

/-- A site's function as one definition of the script: its result, its environment's fitting condition and its
application's, each a body over the environment's values as the first parameters and the arguments after them. A
question calls it with a captured environment, so the body is encoded once however many requests capture one. -/
structure SiteDef (T : TypeTable) (L : Layout) (Γ ps : List Ty) (r : Ty) where
  hΓ : Ty.isStructureFrees T Γ = true
  hF : Ty.holdsFns T Γ = false
  hps : ps.all Ty.termCoded = true
  hr : r.termCoded = true
  out : Term (L.sort r)
  fits : Term .bool
  appFits : Term .bool

/-- The site's definition: its body encoded at the parameters' codes, or the gap the body has. -/
def _root_.Tazuna.Ir.StructureFreeSite.define {Γ ps : List Ty} {r : Ty} (s : StructureFreeSite T Γ (.fn ps r))
    (hps : ps.all Ty.termCoded = true) (hr : r.termCoded = true) : Except EncodeGap (SiteDef T L Γ ps r) := do
  let (f, c1) ← s.code L (paramCodes Γ (all_termCoded_of_env s.hΓ s.hF) 0)
  let (o, c2) ← f (paramCodes ps hps Γ.length)
  pure ⟨s.hΓ, s.hF, hps, hr, Code.sorted r o hr, c1, c2⟩

variable {L} in
/-- A call's arguments: the environment's codes, then the arguments'. -/
def SiteDef.args {Γ ps : List Ty} {r : Ty} (d : SiteDef T L Γ ps r) (σ : Codes L Γ) (xs : Codes L ps) : List (Σ s, Term s) :=
  Codes.sorted Γ (all_termCoded_of_env d.hΓ d.hF) σ ++ Codes.sorted ps d.hps xs

variable {L} in
/-- The site's function at the environment `σ` applied to `xs`: its result, its environment's fitting condition, and
its application's. -/
def SiteDef.call {Γ ps : List Ty} {r : Ty} (d : SiteDef T L Γ ps r) (σ : Codes L Γ) (xs : Codes L ps) :
    Code L r × Term .bool × Term .bool :=
  let args := d.args σ xs
  (Code.ofSorted r (.call d.out.unshared args) d.hr, callFits d.fits args, callFits d.appFits args)

/-- A top-level handler as one definition of the script: its result and its application's fitting condition, each a
body over the arguments as parameters, and its closure's fitting condition, which reads no argument. Everything that
can have no terms failed in building it, so a question applies it without failing. -/
structure HandlerDef (L : Layout) (ps : List Ty) (r : Ty) where
  hps : ps.all Ty.termCoded = true
  hr : r.termCoded = true
  out : Term (L.sort r)
  fits : Term .bool
  appFits : Term .bool

variable {L} in
/-- The handler applied to `xs`: its result and its application's fitting condition. -/
def HandlerDef.call {ps : List Ty} {r : Ty} (d : HandlerDef L ps r) (xs : Codes L ps) : Code L r × Term .bool :=
  let args := Codes.sorted ps d.hps xs
  (Code.ofSorted r (.call d.out.unshared args) d.hr, callFits d.appFits args)

variable {L} in
/-- The handler as a function's code, which never fails: what the encoding's theorems read. -/
def HandlerDef.code {ps : List Ty} {r : Ty} (d : HandlerDef L ps r) : Code L (.fn ps r) :=
  fun xs => .ok (d.call xs)

/-- The handler's definition: its closure's body encoded at the parameters' codes, or the gap it has. -/
def _root_.Tazuna.Ir.Closure.define {ps : List Ty} {r : Ty} (f : Closure T (.fn ps r)) (hps : ps.all Ty.termCoded = true)
    (hr : r.termCoded = true) : Except EncodeGap (HandlerDef L ps r) := do
  let σ ← envCodes (T := T) L f.Γ f.source.hΓ f.source.hF (Ty.up _ f.source.hΓ f.env)
  let (s, c1) ← f.source.code L σ
  let (o, c2) ← s (paramCodes ps hps 0)
  pure ⟨hps, hr, Code.sorted r o hr, c1, c2⟩

/-- A reaction's `react` defined once. -/
abbrev ReactionDef {d e : Ty} (he : e.termCoded = true) (x : ReactionV T d e) : Type :=
  Memo (x.react.define L (by simp only [List.all_cons, List.all_nil, he, Bool.and_true]; rfl) rfl)

end

section
variable {M : SolverModel} {L : Layout}

theorem envCodes_cons {t : Ty} {Γ : List Ty} {hd : Ty.isStructureFrees T (t :: Γ) = true} {hf : Ty.holdsFns T (t :: Γ) = false}
    {x : t.den T} {xs : Ty.dens T Γ} {c : Code L t} {cs : Codes L Γ} (h : envCodes L (t :: Γ) hd hf (x, xs) = .ok (c, cs)) :
    ∃ y, embedT L t x = some y ∧ Code.ofSorted? t y = some c ∧
      envCodes L Γ (isStructureFrees_cons hd).2 (holdsFns_cons hf).2 xs = .ok cs := by
  obtain ⟨w, hw, h⟩ := bind_ok.1 h
  obtain ⟨cs', hcs, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  exact ⟨w, need_ok.1 hw, Code.ofSorted?_some, hcs⟩

theorem envCodes_rels : (Γ : List Ty) → (hd : Ty.isStructureFrees T Γ = true) → (hf : Ty.holdsFns T Γ = false) → (ρ : Ty.dens T Γ) →
    (σ : Codes L Γ) → envCodes L Γ hd hf ρ = .ok σ → Rels M L Γ ρ σ
  | [], _, _, (), (), _ => trivial
  | _ :: Γ, _, _, (x, xs), (_, cs), h => by
    obtain ⟨y, hy, hc, hcs⟩ := envCodes_cons h
    obtain ⟨w, hw, hyw⟩ := embedT_denote hy M
    exact ⟨(rel_ofSorted? hc _).2 (by rw [hyw]; exact embed_rel _ _ _ hw), envCodes_rels Γ _ _ xs cs hcs⟩

end

section
variable (L : Layout)

variable {L} in
def tupleCodes (d : Nat) : (Γ : List Ty) → Ty.isStructureFrees T Γ = true → Ty.holdsFns T Γ = false → Term (.dt d) → Nat → Codes L Γ
  | [], _, _, _, _ => ()
  | t :: Γ, hd, hf, x, i => (Code.ofSorted t (.sel d 0 i x) (Ty.termCoded_of_isStructureFree (isStructureFrees_cons hd).1 (holdsFns_cons hf).1),
    tupleCodes d Γ (isStructureFrees_cons hd).2 (holdsFns_cons hf).2 x (i + 1))

end

section
variable {M : SolverModel} {L : Layout}

theorem tupleCodes_rels {d : Nat} {x : Term (.dt d)} : (Γ : List Ty) → (hd : Ty.isStructureFrees T Γ = true) →
    (hf : Ty.holdsFns T Γ = false) → (pre vals : List Val) → (ρ : Ty.dens T Γ) → x.denote M = .ctor d 0 (pre ++ vals) →
    RelVs L Γ ρ vals → Rels M L Γ ρ (tupleCodes d Γ hd hf x pre.length)
  | [], _, _, _, _, _, _, _ => trivial
  | t :: Γ, hd, hf, pre, vals, (y, ys), hx, ⟨w, ws, hv, hw, hws⟩ => by
    subst hv
    refine ⟨(rel_ofSorted? Code.ofSorted?_some _).2 ?_, ?_⟩
    · rw [sel_ctorT (w := w) _ hx (by simp)]; exact hw
    · have := tupleCodes_rels Γ (isStructureFrees_cons hd).2 (holdsFns_cons hf).2 (pre ++ [w]) ws ys (by simpa using hx) hws
      simpa using this

end

end Tazuna.Smt
