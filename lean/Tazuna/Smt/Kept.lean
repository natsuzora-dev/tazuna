import Tazuna.Smt.Wf
import Tazuna.Smt.Arms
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


def envCodes : (Γ : List Ty) → Ty.isStructureFrees T Γ = true → Ty.holdsFns T Γ = false → Ty.dens T Γ → EncM (Codes L Γ)
  | [], _, _, () => pure ()
  | t :: Γ, hd, hf, (x, xs) => do
    let y ← ((← needB (lacks T t) (embedT L t x)) : B _)
    pure (Code.ofSorted t y (Ty.termCoded_of_isStructureFree (isStructureFrees_cons hd).1 (holdsFns_cons hf).1),
      ← envCodes Γ (isStructureFrees_cons hd).2 (holdsFns_cons hf).2 xs)

def _root_.Tazuna.Ir.Site.code {Γ : List Ty} {t : Ty} (s : Site T Γ t) (σ : Codes L Γ) : Enc (Code L t) := do
  encode L (← (s.defs.encode L : B _)) s.body σ

theorem all_termCoded_cons {t : Ty} {ts : List Ty} (h : (t :: ts).all Ty.termCoded = true) :
    t.termCoded = true ∧ ts.all Ty.termCoded = true := by
  simpa using h

variable {L} in
/-- The codes of a definition's parameters: the `i`-th is `.param i`. -/
def paramCodes : (ps : List Ty) → ps.all Ty.termCoded = true → Nat → B (Codes L ps)
  | [], _, _ => pure ()
  | t :: ts, h, i => do
    let x ← B.param _ i
    pure (Code.ofSorted t x (all_termCoded_cons h).1, ← paramCodes ts (all_termCoded_cons h).2 (i + 1))

variable {L} in
/-- The arguments of a call: each code as the one term of its sort. -/
def Codes.sorted : (ps : List Ty) → ps.all Ty.termCoded = true → Codes L ps → List (Σ s, Tm s)
  | [], _, () => []
  | t :: ts, h, (c, cs) => ⟨L.sort t, Code.sorted t c (all_termCoded_cons h).1⟩ :: Codes.sorted ts (all_termCoded_cons h).2 cs

variable {L} in
theorem Codes.sorted_sorts : (ps : List Ty) → (h : ps.all Ty.termCoded = true) → (xs : Codes L ps) →
    (Codes.sorted ps h xs).map (·.1) = ps.map L.sort
  | [], _, () => rfl
  | _ :: ts, _, (_, cs) => by simp only [Codes.sorted, List.map_cons, Codes.sorted_sorts ts _ cs]

/-- The condition a call fits the bounds under: a constant stays a constant. -/
def callFits (c : Tm .bool) (args : List (Σ s, Tm s)) : B (Tm .bool) := fun st =>
  match B.litAt? st.tab c.id with
  | some _ => (c, st)
  | none => B.call c args st

/-- A closure's body at its environment's codes: a function's code, which each argument can still make fail. -/
def _root_.Tazuna.Ir.Closure.body {t : Ty} (f : Closure T t) : Enc (Code L t) := do
  let σ ← envCodes (T := T) L f.Γ f.source.hΓ f.source.hF (Ty.up _ f.source.hΓ f.env)
  f.source.code L σ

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
  out : Tm (L.sort r)
  fits : Tm .bool
  appFits : Tm .bool

/-- The site's definition: its body encoded at the parameters' codes, or the gap the body has. -/
def _root_.Tazuna.Ir.StructureFreeSite.define {Γ ps : List Ty} {r : Ty} (s : StructureFreeSite T Γ (.fn ps r))
    (hps : ps.all Ty.termCoded = true) (hr : r.termCoded = true) : EncM (SiteDef T L Γ ps r) := do
  let (f, c1) ← s.code L (← (paramCodes Γ (all_termCoded_of_env s.hΓ s.hF) 0 : B _))
  let (o, c2) ← f (← (paramCodes ps hps Γ.length : B _))
  pure ⟨s.hΓ, s.hF, hps, hr, Code.sorted r o hr, c1, c2⟩

variable {L} in
/-- A call's arguments: the environment's codes, then the arguments'. -/
def SiteDef.args {Γ ps : List Ty} {r : Ty} (d : SiteDef T L Γ ps r) (σ : Codes L Γ) (xs : Codes L ps) : List (Σ s, Tm s) :=
  Codes.sorted Γ (all_termCoded_of_env d.hΓ d.hF) σ ++ Codes.sorted ps d.hps xs

variable {L} in
/-- The site's function at the environment `σ` applied to `xs`: its result, its environment's fitting condition, and
its application's. -/
def SiteDef.call {Γ ps : List Ty} {r : Ty} (d : SiteDef T L Γ ps r) (σ : Codes L Γ) (xs : Codes L ps) :
    B (Code L r × Tm .bool × Tm .bool) := do
  let args := d.args σ xs
  pure (Code.ofSorted r (← B.call d.out args) d.hr, ← callFits d.fits args, ← callFits d.appFits args)

def lastArms (tt : Ir.TypeTable) {s : SmtSort} (ss : List SmtSort) (out : Tm s) (fits : Tm .bool) :
    B (Option (LastArms ss out fits)) :=
  match h : ss.getLast? with
  | some (.dt e) =>
    match L.types[e]? >>= L.datatype? tt with
    | some dt =>
      if 2 ≤ dt.ctors.length then do
        let o ← B.armsOf out ss.dropLast e dt.ctors
        let f ← B.armsOf fits ss.dropLast e dt.ctors
        pure (some ⟨ss.dropLast, e, by obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 h; simp, o, f⟩)
      else pure none
    | none => pure none
  | _ => pure none

variable {L} in
/-- `call` with its result's branches and constructors built at the call (`Term.openRes`): the same value
(`SiteDef.callOpen_denote`), whose constructors a reader of its fields sees. -/
def SiteDef.callOpen {Γ ps : List Ty} {r : Ty} (d : SiteDef T L Γ ps r) (σ : Codes L Γ) (xs : Codes L ps) :
    B (Code L r × Tm .bool × Tm .bool) := do
  let (o, f) ← d.call σ xs
  pure (Code.ofSorted r (← B.openRes (Code.sorted r o d.hr)) d.hr, f)

/-- A top-level handler as one definition of the script: its result and its application's fitting condition, each a
body over the arguments as parameters, and its closure's fitting condition, which reads no argument. Everything that
can have no terms failed in building it, so a question applies it without failing. -/
structure HandlerDef (L : Layout) (ps : List Ty) (r : Ty) where
  hps : ps.all Ty.termCoded = true
  hr : r.termCoded = true
  out : Tm (L.sort r)
  fits : Tm .bool
  appFits : Tm .bool
  arms : Option (LastArms (ps.map L.sort) out appFits)

variable {L} in
/-- The handler applied to `xs`: its result and its application's fitting condition, each through the arm of the last
argument's constructor where the argument builds one. -/
def HandlerDef.call {ps : List Ty} {r : Ty} (d : HandlerDef L ps r) (xs : Codes L ps) : B (Code L r × Tm .bool) :=
  let args := Codes.sorted ps d.hps xs
  match d.arms with
  | some A => do
    let o ← A.callOut args (Codes.sorted_sorts ps d.hps xs)
    pure (Code.ofSorted r o d.hr, ← A.callFits args (Codes.sorted_sorts ps d.hps xs))
  | none => do pure (Code.ofSorted r (← B.call d.out args) d.hr, ← callFits d.appFits args)

variable {L} in
/-- `call` with its result opened, as `SiteDef.callOpen`. -/
def HandlerDef.callOpen {ps : List Ty} {r : Ty} (d : HandlerDef L ps r) (xs : Codes L ps) : B (Code L r × Tm .bool) := do
  let (o, f) ← d.call xs
  pure (Code.ofSorted r (← B.openRes (Code.sorted r o d.hr)) d.hr, f)

variable {L} in
/-- The handler as a function's code, which never fails: what the encoding's theorems read. -/
def HandlerDef.code {ps : List Ty} {r : Ty} (d : HandlerDef L ps r) : Code L (.fn ps r) :=
  fun xs => (d.call xs : B _)

/-- The handler's definition: its closure's body encoded at the parameters' codes, or the gap it has. -/
def _root_.Tazuna.Ir.Closure.define {ps : List Ty} {r : Ty} (f : Closure T (.fn ps r)) (hps : ps.all Ty.termCoded = true)
    (hr : r.termCoded = true) : EncM (HandlerDef L ps r) := do
  let (s, c1) ← f.body L
  let (o, c2) ← s (← (paramCodes ps hps 0 : B _))
  let out := Code.sorted r o hr
  pure ⟨hps, hr, out, c1, c2, ← (lastArms L T (ps.map L.sort) out c2 : B _)⟩

/-- A reaction's `react` defined once. -/
abbrev ReactionDef {d e : Ty} (he : e.termCoded = true) (x : ReactionV T d e) : Type :=
  DefOf (x.react.define L (by simp only [List.all_cons, List.all_nil, he, Bool.and_true]; rfl) rfl)

end

section
variable {M : SolverModel} {L : Layout}
open TermTable

theorem Codes.sorted?_eq : (ps : List Ty) → (h : ps.all Ty.termCoded = true) → (ss : Codes L ps) →
    Codes.sorted? ps ss = some (Codes.sorted ps h ss)
  | [], _, () => rfl
  | _ :: ts, h, (s, ss) => by
    simp [Codes.sorted?, Codes.sorted, Code.sorted?_eq (h := (all_termCoded_cons h).1),
      Codes.sorted?_eq ts (all_termCoded_cons h).2 ss]

theorem Codes.Valid.sorted {X : TermTable} {ps : List Ty} {h : ps.all Ty.termCoded = true} {ss : Codes L ps}
    (hv : Codes.Valid X ps ss) : X.AllValid (Codes.sorted ps h ss) :=
  hv.allValid (Codes.sorted?_eq ps h ss)

theorem sorted_ofSorted {t : Ty} (ht : t.termCoded = true) (x : Tm (L.sort t)) :
    Code.sorted t (Code.ofSorted (L := L) t x ht) ht = x := by
  simp [Code.sorted, Code.sorted?_ofSorted ht x]

theorem Code.Valid.ofSorted {X : TermTable} {t : Ty} {x : Tm (L.sort t)} (ht : t.termCoded = true) (hx : x.Valid X) :
    Code.Valid X t (Code.ofSorted t x ht) :=
  Code.valid_of_sorted (Code.sorted?_ofSorted ht x) hx

/-- An environment's codes: built in the table, each the term of its value. -/
theorem envCodes_made : (Γ : List Ty) → (hd : Ty.isStructureFrees T Γ = true) → (hf : Ty.holdsFns T Γ = false) →
    (ρ : Ty.dens T Γ) → (st : Interning) →
    MadeOk st ((envCodes L Γ hd hf ρ).run st) fun X σ => Codes.Valid X Γ σ ∧ ∀ M, Rels M L X Γ ρ σ
  | [], _, _, (), _ => MadeOk.pure fun _ _ => ⟨trivial, fun _ => trivial⟩
  | t :: Γ, hd, hf, (x, xs), st => by
    simp only [envCodes]
    refine MadeOk.bind (MadeOk.needB (P := fun _ y => embedT L t x = some y) fun _ h _ _ => h)
      fun yb st1 _ hyb => ?_
    obtain ⟨w, hw, hm⟩ := embedT_made (st := st1) (hyb _ (Le.refl _))
    refine MadeOk.bind (MadeOk.ofB hm) fun y st2 _ hy => ?_
    refine MadeOk.bind (envCodes_made Γ _ _ xs st2) fun cs st3 h3 hcs => MadeOk.pure fun X hX => ?_
    have hyX := hy X (h3.trans hX)
    obtain ⟨hcv, hcr⟩ := hcs X hX
    exact ⟨⟨Code.Valid.ofSorted _ hyX.1, hcv⟩,
      fun M => ⟨(rel_ofSorted _).2 ⟨hyX.1, by rw [hyX.2 M]; exact embed_rel _ _ _ hw⟩, hcr M⟩⟩

/-- The parameters' codes from `i` on: built in the table, and in a model whose parameters from `i` on are `vals`,
related to what `vals` relate to. -/
theorem paramCodes_made : (ps : List Ty) → (h : ps.all Ty.termCoded = true) → (i : Nat) → {st : Interning} →
    Made st (paramCodes (L := L) ps h i st) fun X ss => Codes.Valid X ps ss ∧
      ∀ M (xs : Ty.dens T ps) vals, (∀ j v, vals[j]? = some v → M.params (i + j) = v) → RelVs L ps xs vals →
        Rels M L X ps xs ss
  | [], _, _, _ => Made.pure' fun _ _ => ⟨trivial, fun _ _ _ _ _ => trivial⟩
  | t :: ts, h, i, _ => by
    simp only [paramCodes]
    refine Made.bind' (B.param_made _ i) fun x _ _ hx => Made.bind' (paramCodes_made ts _ (i + 1))
      fun _ _ h2 hxs => Made.pure' fun X hX => ?_
    have hxX := hx X (h2.trans hX)
    obtain ⟨hv, hr⟩ := hxs X hX
    refine ⟨⟨Code.Valid.ofSorted _ hxX.1, hv⟩, fun M ⟨y, ys⟩ vals hp hrv => ?_⟩
    obtain ⟨w, ws, rfl, hw, hws⟩ := hrv
    refine ⟨(rel_ofSorted _).2 ⟨hxX.1, ?_⟩, hr M ys ws (fun j v hj => ?_) hws⟩
    · rw [hxX.2 M, show i = i + 0 from rfl, hp 0 w rfl]; exact hw
    · rw [show i + 1 + j = i + (j + 1) by omega]; exact hp (j + 1) v hj

/-- `callFits` is the call: a constant reads no parameter. -/
theorem callFits_made {st : Interning} {c : Tm .bool} {args : List (Σ s, Tm s)} (hc : c.Valid st.tab)
    (ha : st.tab.AllValid args) :
    Made st (callFits c args st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = T.den (M.at (T.dens M args)) c.id := by
  unfold callFits
  split
  · rename_i b hl
    exact Made.pure' fun T hT => ⟨hc.le hT, fun M => by rw [B.litAt?_den hT hl, B.litAt?_den hT hl]⟩
  · exact B.call_made hc ha

theorem lastArms_made (tt : Ir.TypeTable) {s : SmtSort} (ss : List SmtSort) {out : Tm s} {fits : Tm .bool}
    {st : Interning} (ho : out.Valid st.tab) (hf : fits.Valid st.tab) :
    Made st (lastArms L tt ss out fits st) fun T o => ∀ A, o = some A → A.Ok T := by
  suffices h : ∀ b, b = lastArms L tt ss out fits → Made st (b st) fun T o => ∀ A, o = some A → A.Ok T from
    h _ rfl
  intro b hb
  unfold lastArms at hb
  split at hb
  · split at hb
    · split at hb
      · subst hb
        refine Made.bind' (armsOf_made ho _ _ _) fun _ _ h1 hoA => Made.bind' (armsOf_made (hf.le h1) _ _ _)
          fun _ _ h2 hfA => Made.pure' fun T hT A hA => ?_
        cases hA
        exact ⟨hoA T (h2.trans hT), hfA T hT⟩
      · subst hb; exact Made.pure' fun _ _ _ h => nomatch h
    · subst hb; exact Made.pure' fun _ _ _ h => nomatch h
  · subst hb; exact Made.pure' fun _ _ _ h => nomatch h

/-- A handler's definition built in `X`: its terms and its arms. -/
def HandlerDef.Built {ps : List Ty} {r : Ty} (X : TermTable) (d : HandlerDef L ps r) : Prop :=
  d.out.Valid X ∧ d.fits.Valid X ∧ d.appFits.Valid X ∧ ∀ A, d.arms = some A → A.Ok X

theorem HandlerDef.Built.le {ps : List Ty} {r : Ty} {X X' : TermTable} {d : HandlerDef L ps r} (h : d.Built X)
    (hle : X.Le X') : d.Built X' :=
  ⟨h.1.le hle, h.2.1.le hle, h.2.2.1.le hle, fun A hA => (h.2.2.2 A hA).le hle⟩

/-- What a call of a handler builds: its body's result and application condition read at the arguments, whichever
arm it takes. -/
abbrev CallMeans {r : Ty} (T : TermTable) (hr : r.termCoded = true) (out : Tm (L.sort r)) (appFits : Tm .bool)
    (args : List (Σ s, Tm s)) (oc : Code L r × Tm .bool) : Prop :=
  Code.Valid T r oc.1 ∧ oc.2.Valid T ∧ ∀ M, T.den M (Code.sorted r oc.1 hr).id = T.den (M.at (T.dens M args)) out.id ∧
    T.den M oc.2.id = T.den (M.at (T.dens M args)) appFits.id

theorem HandlerDef.call_made {ps : List Ty} {r : Ty} {st : Interning} {d : HandlerDef L ps r} (hd : d.Built st.tab)
    {xs : Codes L ps} (hxs : Codes.Valid st.tab ps xs) :
    Made st (d.call xs st) (CallMeans · d.hr d.out d.appFits (Codes.sorted ps d.hps xs)) := by
  have ha := hxs.sorted (h := d.hps)
  unfold HandlerDef.call
  cases hA : d.arms with
  | some A =>
    refine Made.bind' (LastArms.callOut_made (hd.2.2.2 A hA) _ ha) fun o st1 h1 ho =>
      Made.bind' (LastArms.callFits_made ((hd.2.2.2 A hA).le h1) _ (fun x hx => (ha x hx).le h1))
      fun f _ h2 hf => Made.pure' fun T hT => ?_
    have hoT := ho T (h2.trans hT)
    refine ⟨Code.Valid.ofSorted d.hr hoT.1, (hf T hT).1, fun M => ⟨?_, (hf T hT).2 M⟩⟩
    rw [sorted_ofSorted]
    exact hoT.2 M
  | none =>
    refine Made.bind' (B.call_made hd.1 ha) fun o st1 h1 ho =>
      Made.bind' (callFits_made (hd.2.2.1.le h1) (fun x hx => (ha x hx).le h1)) fun f _ h2 hf =>
      Made.pure' fun T hT => ?_
    have hoT := ho T (h2.trans hT)
    refine ⟨Code.Valid.ofSorted d.hr hoT.1, (hf T hT).1, fun M => ⟨?_, (hf T hT).2 M⟩⟩
    rw [sorted_ofSorted]
    exact hoT.2 M

theorem HandlerDef.callOpen_made {ps : List Ty} {r : Ty} {st : Interning} {d : HandlerDef L ps r} (hd : d.Built st.tab)
    {xs : Codes L ps} (hxs : Codes.Valid st.tab ps xs) :
    Made st (d.callOpen xs st) (CallMeans · d.hr d.out d.appFits (Codes.sorted ps d.hps xs)) := by
  unfold HandlerDef.callOpen
  refine Made.bind' (HandlerDef.call_made hd hxs) fun oc st1 _ hoc => ?_
  obtain ⟨o, f⟩ := oc
  have h1 := hoc _ (Le.refl _)
  refine Made.bind' (B.openRes_made _ (h1.1.sorted Code.sorted?_eq)) fun y _ h2 hy => Made.pure' fun T hT => ?_
  have hyT := hy T hT
  obtain ⟨-, hfv, hm⟩ := hoc T (h2.trans hT)
  refine ⟨Code.Valid.ofSorted d.hr hyT.1, hfv, fun M => ⟨?_, (hm M).2⟩⟩
  rw [sorted_ofSorted, hyT.2 M]
  exact (hm M).1

/-- A site's definition built in `X`. -/
def SiteDef.Built {Γ ps : List Ty} {r : Ty} (X : TermTable) (d : SiteDef T L Γ ps r) : Prop :=
  d.out.Valid X ∧ d.fits.Valid X ∧ d.appFits.Valid X

theorem SiteDef.Built.le {Γ ps : List Ty} {r : Ty} {X X' : TermTable} {d : SiteDef T L Γ ps r} (h : d.Built X)
    (hle : X.Le X') : d.Built X' :=
  ⟨h.1.le hle, h.2.1.le hle, h.2.2.le hle⟩

/-- What a call of a site's definition builds: the result, the environment's and the application's conditions, each
the definition's read at the arguments. -/
abbrev SiteCallMeans {r : Ty} (T : TermTable) (hr : r.termCoded = true) (out : Tm (L.sort r)) (fits appFits : Tm .bool)
    (args : List (Σ s, Tm s)) (oc : Code L r × Tm .bool × Tm .bool) : Prop :=
  Code.Valid T r oc.1 ∧ oc.2.1.Valid T ∧ oc.2.2.Valid T ∧ ∀ M,
    T.den M (Code.sorted r oc.1 hr).id = T.den (M.at (T.dens M args)) out.id ∧
    T.den M oc.2.1.id = T.den (M.at (T.dens M args)) fits.id ∧ T.den M oc.2.2.id = T.den (M.at (T.dens M args)) appFits.id

theorem SiteDef.call_made {Γ ps : List Ty} {r : Ty} {st : Interning} {d : SiteDef T L Γ ps r} (hd : d.Built st.tab)
    {σ : Codes L Γ} (hσ : Codes.Valid st.tab Γ σ) {xs : Codes L ps} (hxs : Codes.Valid st.tab ps xs) :
    Made st (d.call σ xs st) (SiteCallMeans · d.hr d.out d.fits d.appFits (d.args σ xs)) := by
  have ha : st.tab.AllValid (d.args σ xs) := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact hσ.sorted x hx
    · exact hxs.sorted x hx
  unfold SiteDef.call
  refine Made.bind' (B.call_made hd.1 ha) fun o st1 h1 ho =>
    Made.bind' (callFits_made (hd.2.1.le h1) (fun x hx => (ha x hx).le h1)) fun f st2 h2 hf =>
    Made.bind' (callFits_made (hd.2.2.le (h1.trans h2)) (fun x hx => (ha x hx).le (h1.trans h2))) fun g _ h3 hg =>
    Made.pure' fun T hT => ?_
  have hoT := ho T (h2.trans (h3.trans hT))
  have hfT := hf T (h3.trans hT)
  refine ⟨Code.Valid.ofSorted d.hr hoT.1, hfT.1, (hg T hT).1, fun M => ⟨?_, hfT.2 M, (hg T hT).2 M⟩⟩
  rw [sorted_ofSorted]
  exact hoT.2 M

theorem SiteDef.callOpen_made {Γ ps : List Ty} {r : Ty} {st : Interning} {d : SiteDef T L Γ ps r} (hd : d.Built st.tab)
    {σ : Codes L Γ} (hσ : Codes.Valid st.tab Γ σ) {xs : Codes L ps} (hxs : Codes.Valid st.tab ps xs) :
    Made st (d.callOpen σ xs st) (SiteCallMeans · d.hr d.out d.fits d.appFits (d.args σ xs)) := by
  unfold SiteDef.callOpen
  refine Made.bind' (SiteDef.call_made hd hσ hxs) fun oc st1 _ hoc => ?_
  obtain ⟨o, f⟩ := oc
  have h1 := hoc _ (Le.refl _)
  refine Made.bind' (B.openRes_made _ (h1.1.sorted Code.sorted?_eq)) fun y _ h2 hy => Made.pure' fun T hT => ?_
  have hyT := hy T hT
  obtain ⟨-, hfv, hgv, hm⟩ := hoc T (h2.trans hT)
  refine ⟨Code.Valid.ofSorted d.hr hyT.1, hfv, hgv, fun M => ⟨?_, (hm M).2⟩⟩
  rw [sorted_ofSorted, hyT.2 M]
  exact (hm M).1

end

section
variable (L : Layout)

variable {L} in
def tupleCodes (d : Nat) : (Γ : List Ty) → Ty.isStructureFrees T Γ = true → Ty.holdsFns T Γ = false → Tm (.dt d) → Nat → B (Codes L Γ)
  | [], _, _, _, _ => pure ()
  | t :: Γ, hd, hf, x, i => do
    let y ← B.sel d 0 i x
    pure (Code.ofSorted t y (Ty.termCoded_of_isStructureFree (isStructureFrees_cons hd).1 (holdsFns_cons hf).1),
      ← tupleCodes d Γ (isStructureFrees_cons hd).2 (holdsFns_cons hf).2 x (i + 1))

end

section
variable {M : SolverModel} {L : Layout}
open TermTable

/-- The fields of a tuple from position `i` on as codes: built in the table, and where the tuple's value holds
`vals` from `i` on, related to what `vals` relate to. -/
theorem tupleCodes_made {d : Nat} {x : Tm (.dt d)} : (Γ : List Ty) → (hd : Ty.isStructureFrees T Γ = true) →
    (hf : Ty.holdsFns T Γ = false) → (i : Nat) → {st : Interning} → x.Valid st.tab →
    Made st (tupleCodes (L := L) d Γ hd hf x i st) fun X σ => Codes.Valid X Γ σ ∧
      ∀ M pre vals (ρ : Ty.dens T Γ), X.den M x.id = .ctor d 0 (pre ++ vals) → pre.length = i → RelVs L Γ ρ vals →
        Rels M L X Γ ρ σ
  | [], _, _, _, _, _ => Made.pure' fun _ _ => ⟨trivial, fun _ _ _ _ _ _ _ => trivial⟩
  | t :: Γ, hd, hf, i, _, hx => by
    simp only [tupleCodes]
    refine Made.bind' (B.sel_made (s := L.sort t) (k := 0) (j := i) hx) fun y _ h1 hy =>
      Made.bind' (tupleCodes_made Γ _ _ (i + 1) (hx.le h1)) fun _ _ h2 hys => Made.pure' fun X hX => ?_
    have hyX := hy X (h2.trans hX)
    obtain ⟨hv, hr⟩ := hys X hX
    refine ⟨⟨Code.Valid.ofSorted _ hyX.1, hv⟩, fun M pre vals ⟨z, zs⟩ hxv hl hrv => ?_⟩
    obtain ⟨w, ws, rfl, hw, hws⟩ := hrv
    refine ⟨(rel_ofSorted _).2 ⟨hyX.1, ?_⟩, hr M (pre ++ [w]) ws zs (by simpa using hxv) (by simp [hl]) hws⟩
    rw [hyX.2 M, hxv, ← hl, SolverModel.sel_self _ (by simp)]
    simpa using hw

end

end Tazuna.Smt
