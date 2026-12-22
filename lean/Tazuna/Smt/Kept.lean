import Tazuna.Smt.Wf
import Tazuna.Smt.Arms
import Tazuna.Smt.Errors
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
    (ρ : Ty.dens T Γ) → (st : TermTable) →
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
theorem paramCodes_made : (ps : List Ty) → (h : ps.all Ty.termCoded = true) → (i : Nat) → {st : TermTable} →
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

theorem lastArms_made (tt : Ir.TypeTable) {s : SmtSort} (ss : List SmtSort) {out : Tm s} {fits : Tm .bool}
    {st : TermTable} (ho : out.Valid st) (hf : fits.Valid st) :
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
  ∀ M, T.den M (Code.sorted r oc.1 hr).id = T.den (M.at (T.dens M args)) out.id ∧
    T.den M oc.2.id = T.den (M.at (T.dens M args)) appFits.id

/-- A term as the code of a value of its type. -/
def CodeIn.ofTerm {r : Ty} {t : TermTable} (hr : r.termCoded = true) (x : TmIn t (L.sort r)) : CodeIn L r t :=
  ⟨Code.ofSorted r x.tm hr, Code.Valid.ofSorted hr x.valid⟩

theorem CodeIn.ofTerm_rel {r : Ty} {t X : TermTable} {hr : r.termCoded = true} (x : TmIn t (L.sort r)) (h : t.Le X)
    {a : r.den T} : Smt.Rel M L X r a (CodeIn.ofTerm hr x).val ↔ RelV L r a (X.den M x.id) :=
  (rel_ofSorted (h := hr) a).trans ⟨fun h => h.2, fun ha => ⟨x.valid.le h, ha⟩⟩

/-- A code as the one term of its sort. -/
def CodeIn.term {r : Ty} {t : TermTable} (hr : r.termCoded = true) (c : CodeIn L r t) : TmIn t (L.sort r) :=
  ⟨(Code.sorted r c.val hr).id, c.valid.sorted (Code.sorted?_eq (h := hr))⟩

/-- The codes of one argument. -/
def CodeIn.single {a : Ty} {t : TermTable} (c : CodeIn L a t) : CodesIn L [a] t := ⟨(c.val, ()), c.valid, trivial⟩

/-- The arguments of a call. -/
def CodesIn.args {ps : List Ty} {t : TermTable} (h : ps.all Ty.termCoded = true) (xs : CodesIn L ps t) : ArgsIn t :=
  ⟨Codes.sorted ps h xs.val, xs.valid.sorted⟩

/-- A term built as `body` read at `as` stays that. -/
theorem _root_.Tazuna.Smt.Grown.keeps_at {t : TermTable} {s : SmtSort} {x : Grown t (TmIn · s)} {body : Tm s} (hb : body.Valid t)
    (as : ArgsIn t) (h : ∀ M, x.den M = t.den (M.at (t.dens M as.args)) body.id) :
    x.Keeps fun X r => ∀ M, X.den M r.id = X.den (M.at (X.dens M as.args)) body.id := fun X hX M => by
  have hle := x.le.trans hX
  rw [TmIn.den_at _ hX, Grown.val_den, h, dens_le hle M as.valid, den_le hle _ hb.1]

section
variable {ps : List Ty} {r : Ty} {d : HandlerDef L ps r} {X0 t : TermTable}

/-- The handler applied to `xs`: its result and its application's fitting condition, each through the arm of the last
argument's constructor where the argument builds one. -/
def HandlerDef.call (hd : d.Built X0) (h0 : X0.Le t) (xs : CodesIn L ps t) :
    Grown t fun u => CodeIn L r u × TmIn u .bool :=
  let as := CodesIn.args d.hps xs
  have hd := hd.le h0
  match hA : d.arms with
  | some A =>
    have h := hd.2.2.2 A hA
    have hs := Codes.sorted_sorts ps d.hps xs.val
    (LastArms.callOut h as hs).bind fun h1 o =>
    (LastArms.callFits (h.le h1) (as.lift h1) hs).bind fun h2 f =>
    .pure (CodeIn.ofTerm d.hr (o.lift h2), f)
  | none =>
    (G.call ⟨d.out.id, hd.1⟩ as).bind fun h1 o =>
    (G.leafCall ⟨d.appFits.id, hd.2.2.1.le h1⟩ (as.lift h1)).bind fun h2 f =>
    .pure (CodeIn.ofTerm d.hr (o.lift h2), f)

/-- `call` with its result's branches and constructors built at the call (`G.openRes`): the same value, whose
constructors a reader of its fields sees. -/
def HandlerDef.callOpen (hd : d.Built X0) (h0 : X0.Le t) (xs : CodesIn L ps t) :
    Grown t fun u => CodeIn L r u × TmIn u .bool :=
  (HandlerDef.call hd h0 xs).bind fun _ oc =>
  (G.openRes (CodeIn.term d.hr oc.1)).bind fun h2 o => .pure (CodeIn.ofTerm d.hr o, oc.2.lift h2)

theorem HandlerDef.call_keeps (hd : d.Built X0) (h0 : X0.Le t) (xs : CodesIn L ps t) :
    (HandlerDef.call hd h0 xs).Keeps fun X o =>
      CallMeans X d.hr d.out d.appFits (Codes.sorted ps d.hps xs.val) (o.1.val, o.2.tm) := by
  unfold HandlerDef.call
  have hd' := hd.le h0
  dsimp only
  split
  · rename_i A hA
    have h := hd'.2.2.2 A hA
    refine .bind (Grown.keeps_at hd'.1 _ (LastArms.callOut_den h _ _)) fun h1 _ ho => ?_
    refine .bind (Grown.keeps_at (hd'.2.2.1.le h1) _ (LastArms.callFits_den (h.le h1) _ _)) fun h2 _ hf =>
      fun X hX M => ⟨?_, hf X hX M⟩
    exact (congrArg (fun y : Tm _ => X.den M y.id) (sorted_ofSorted d.hr _)).trans (ho X (h2.trans hX) M)
  · refine .bind (Grown.keeps_at hd'.1 _ (G.call_den _ _)) fun h1 _ ho => ?_
    refine .bind (Grown.keeps_at (hd'.2.2.1.le h1) _ (G.leafCall_den _ _)) fun h2 f hf =>
      fun X hX M => ⟨?_, hf X hX M⟩
    exact (congrArg (fun y : Tm _ => X.den M y.id) (sorted_ofSorted d.hr _)).trans (ho X (h2.trans hX) M)

theorem HandlerDef.callOpen_keeps (hd : d.Built X0) (h0 : X0.Le t) (xs : CodesIn L ps t) :
    (HandlerDef.callOpen hd h0 xs).Keeps fun X o =>
      CallMeans X d.hr d.out d.appFits (Codes.sorted ps d.hps xs.val) (o.1.val, o.2.tm) :=
  .bind (HandlerDef.call_keeps hd h0 xs) fun _ oc hoc =>
  .bind (G.openRes_keeps (CodeIn.term d.hr oc.1)) fun h2 _ ho X hX M =>
    ⟨((congrArg (fun y : Tm _ => X.den M y.id) (sorted_ofSorted d.hr _)).trans (ho X hX M)).trans
      (hoc X (h2.trans hX) M).1, (hoc X (h2.trans hX) M).2⟩

end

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
  ∀ M, T.den M (Code.sorted r oc.1 hr).id = T.den (M.at (T.dens M args)) out.id ∧
    T.den M oc.2.1.id = T.den (M.at (T.dens M args)) fits.id ∧ T.den M oc.2.2.id = T.den (M.at (T.dens M args)) appFits.id

section
variable {Γ ps : List Ty} {r : Ty} {d : SiteDef T L Γ ps r} {X0 t : TermTable}

/-- A call's arguments: the environment's codes, then the arguments'. -/
def SiteDef.args (d : SiteDef T L Γ ps r) (σ : CodesIn L Γ t) (xs : CodesIn L ps t) : ArgsIn t :=
  let as := CodesIn.args (all_termCoded_of_env d.hΓ d.hF) σ
  let bs := CodesIn.args d.hps xs
  ⟨as.args ++ bs.args, fun x hx => (List.mem_append.1 hx).elim (as.valid x) (bs.valid x)⟩

/-- The site's function at the environment `σ` applied to `xs`: its result, its environment's fitting condition, and
its application's. -/
def SiteDef.call (hd : d.Built X0) (h0 : X0.Le t) (σ : CodesIn L Γ t) (xs : CodesIn L ps t) :
    Grown t fun u => CodeIn L r u × TmIn u .bool × TmIn u .bool :=
  let as := d.args σ xs
  have hd := hd.le h0
  (G.call ⟨d.out.id, hd.1⟩ as).bind fun h1 o =>
  (G.leafCall ⟨d.fits.id, hd.2.1.le h1⟩ (as.lift h1)).bind fun h2 f =>
  (G.leafCall ⟨d.appFits.id, hd.2.2.le (h1.trans h2)⟩ (as.lift (h1.trans h2))).bind fun h3 g =>
  .pure (CodeIn.ofTerm d.hr (o.lift (h2.trans h3)), f.lift h3, g)

/-- `call` with its result opened, as `HandlerDef.callOpen`. -/
def SiteDef.callOpen (hd : d.Built X0) (h0 : X0.Le t) (σ : CodesIn L Γ t) (xs : CodesIn L ps t) :
    Grown t fun u => CodeIn L r u × TmIn u .bool × TmIn u .bool :=
  (SiteDef.call hd h0 σ xs).bind fun _ oc =>
  (G.openRes (CodeIn.term d.hr oc.1)).bind fun h2 o =>
  .pure (CodeIn.ofTerm d.hr o, oc.2.1.lift h2, oc.2.2.lift h2)

theorem SiteDef.call_keeps (hd : d.Built X0) (h0 : X0.Le t) (σ : CodesIn L Γ t) (xs : CodesIn L ps t) :
    (SiteDef.call hd h0 σ xs).Keeps fun X o =>
      SiteCallMeans X d.hr d.out d.fits d.appFits (d.args σ xs).args (o.1.val, o.2.1.tm, o.2.2.tm) := by
  have hd' := hd.le h0
  unfold SiteDef.call
  refine .bind (Grown.keeps_at hd'.1 _ (G.call_den _ _)) fun h1 _ ho => ?_
  refine .bind (Grown.keeps_at (hd'.2.1.le h1) _ (G.leafCall_den _ _)) fun h2 f hf => ?_
  refine .bind (Grown.keeps_at (hd'.2.2.le (h1.trans h2)) _ (G.leafCall_den _ _)) fun h3 _ hg =>
    fun X hX M => ⟨?_, hf X (h3.trans hX) M, hg X hX M⟩
  exact (congrArg (fun y : Tm _ => X.den M y.id) (sorted_ofSorted d.hr _)).trans (ho X (h2.trans (h3.trans hX)) M)

theorem SiteDef.callOpen_keeps (hd : d.Built X0) (h0 : X0.Le t) (σ : CodesIn L Γ t) (xs : CodesIn L ps t) :
    (SiteDef.callOpen hd h0 σ xs).Keeps fun X o =>
      SiteCallMeans X d.hr d.out d.fits d.appFits (d.args σ xs).args (o.1.val, o.2.1.tm, o.2.2.tm) :=
  .bind (SiteDef.call_keeps hd h0 σ xs) fun _ oc hoc =>
  .bind (G.openRes_keeps (CodeIn.term d.hr oc.1)) fun h2 _ ho X hX M =>
    ⟨((congrArg (fun y : Tm _ => X.den M y.id) (sorted_ofSorted d.hr _)).trans (ho X hX M)).trans
      (hoc X (h2.trans hX) M).1, (hoc X (h2.trans hX) M).2⟩

end

end

section
variable {L : Layout}

/-- The fields of a tuple from position `i` on as codes. -/
def tupleCodes {t : TermTable} {d : Nat} : (Γ : List Ty) → Ty.isStructureFrees T Γ = true → Ty.holdsFns T Γ = false →
    TmIn t (.dt d) → Nat → Grown t (CodesIn L Γ)
  | [], _, _, _, _ => .pure ⟨(), trivial⟩
  | a :: Γ, hd, hf, x, i =>
    (G.sel (s := L.sort a) d 0 i x).bind fun h1 y =>
    (tupleCodes Γ (isStructureFrees_cons hd).2 (holdsFns_cons hf).2 (x.lift h1) (i + 1)).bind fun h2 ys =>
    let c := CodeIn.ofTerm (Ty.termCoded_of_isStructureFree (isStructureFrees_cons hd).1 (holdsFns_cons hf).1) (y.lift h2)
    .pure ⟨(c.val, ys.val), c.valid, ys.valid⟩

end

section
variable {M : SolverModel} {L : Layout}
open TermTable

/-- Where the tuple's value holds `vals` from `i` on, its codes are related to what `vals` relate to. -/
theorem tupleCodes_keeps {t : TermTable} {d : Nat} : (Γ : List Ty) → (hd : Ty.isStructureFrees T Γ = true) →
    (hf : Ty.holdsFns T Γ = false) → (x : TmIn t (.dt d)) → (i : Nat) →
    (tupleCodes (L := L) Γ hd hf x i).Keeps fun X σ =>
      ∀ M pre vals (ρ : Ty.dens T Γ), X.den M x.id = .ctor d 0 (pre ++ vals) → pre.length = i → RelVs L Γ ρ vals →
        Rels M L X Γ ρ σ.val
  | [], _, _, _, _ => fun _ _ _ _ _ _ _ _ _ => trivial
  | a :: Γ, hd, hf, x, i => by
    simp only [tupleCodes]
    refine .bind (G.sel_keeps x) fun h1 y hy => ?_
    refine .bind (tupleCodes_keeps Γ (isStructureFrees_cons hd).2 (holdsFns_cons hf).2 (x.lift h1) (i + 1))
      fun h2 ys hys => fun X hX M pre vals ⟨z, zs⟩ hxv hl hrv => ?_
    obtain ⟨w, ws, rfl, hw, hws⟩ := hrv
    refine ⟨(CodeIn.ofTerm_rel (y.lift h2) hX).2 ?_,
      hys X hX M (pre ++ [w]) ws zs (by simpa using hxv) (by simp [hl]) hws⟩
    show RelV L a z (X.den M y.id)
    rw [hy X (h2.trans hX) M, hxv, ← hl, SolverModel.sel_self _ (by simp)]
    simpa using hw

end

end Tazuna.Smt
