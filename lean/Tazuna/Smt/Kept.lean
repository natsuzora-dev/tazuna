import Tazuna.Smt.Encode.ExprThm
import Tazuna.Smt.Wf
import Tazuna.Smt.Arms
import Tazuna.Smt.Errors
import Tazuna.Semantics.Sites

/-! The code a definition keeps, built once, and its calls with the condition they fit under. -/

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir BuildE

section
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

theorem all_termCoded_cons {t : Ty} {ts : List Ty} (h : (t :: ts).all Ty.termCoded = true) :
    t.termCoded = true ∧ ts.all Ty.termCoded = true := by
  simpa using h

theorem all_termCoded_of_env : {Γ : List Ty} → Ty.isStructureFrees T Γ = true → Ty.holdsFns T Γ = false →
    Γ.all Ty.termCoded = true
  | [], _, _ => rfl
  | _ :: _, hd, hf => by
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨Ty.termCoded_of_isStructureFree (isStructureFrees_cons hd).1 (holdsFns_cons hf).1,
      all_termCoded_of_env (isStructureFrees_cons hd).2 (holdsFns_cons hf).2⟩

theorem termsCoded_of_all {ps : List Ty} (h : ps.all Ty.termCoded = true) : termsCoded ps := List.all_eq_true.1 h

end

section
variable {L : Layout} {t : TermTable}

namespace GlobalCodes
variable {T : Signatures} {n m : Nat}

def nil : GlobalCodes L T 0 := ⟨#v[], nofun⟩

def push (gs : GlobalCodes L T n) (s : Signature) (h : T.signatures[n]? = some s) (c : (entryCoded L s).Code) :
    GlobalCodes L T (n + 1) where
  entries := gs.entries.push ⟨s, c⟩
  signature i hi := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · rw [Vector.getElem_push_lt hi']; exact gs.signature i hi'
    · rw [Vector.getElem_push_eq]; exact h

theorem valid_push {gs : GlobalCodes L T n} {s : Signature} {h : T.signatures[n]? = some s} {c : (entryCoded L s).Code}
    (hg : gs.Valid t) (hc : (entryCoded L s).Valid t c) : (gs.push s h c).Valid t := by
  have key : ∀ e, e = (gs.push s h c).entries[n] ∨ (∃ i, ∃ hi : i < n, e = gs.entries[i]) → (entryCoded L e.1).Valid t e.2 := by
    rintro e (rfl | ⟨i, hi, rfl⟩)
    · rw [show (gs.push s h c).entries[n] = ⟨s, c⟩ from Vector.getElem_push_eq]; exact hc
    · exact hg i hi
  intro i hi
  refine key _ ?_
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
  · exact .inr ⟨i, hi', Vector.getElem_push_lt hi'⟩
  · exact .inl rfl

theorem entry_spec (gs : GlobalCodes L T n) {s : Signature} (h : T.At m s) (hn : h.place < n) :
    gs.entries[h.place] = ⟨s, gs.entry h hn⟩ := by
  have key : ∀ (e : (s : Signature) × (entryCoded L s).Code) (hs : e.1 = s),
      e = ⟨s, cast (congrArg (fun s => (entryCoded L s).Code) hs) e.2⟩ := by
    rintro ⟨_, _⟩ rfl; rfl
  exact key _ (Option.some.inj ((gs.signature _ hn).symm.trans h.getElem?_place))

theorem entry_of (gs : GlobalCodes L T n) {s : Signature} (h : T.At m s) (hn : h.place < n) {c : (entryCoded L s).Code}
    (e : gs.entries[h.place] = ⟨s, c⟩) : gs.entry h hn = c :=
  eq_of_heq (Sigma.mk.inj ((gs.entry_spec h hn).symm.trans e)).2

end GlobalCodes

/-- What a definition's code says at `X`: a global's stands for its value, exactly where it fits. -/
def EntryOk (M : SolverModel) (X : TermTable) {k : Nat} : (s : Signature) → s.Def T.toSignatures k → (entryCoded L s).Code → Prop
  | .global _ a, e, c => ∀ r, c = .ok r →
      Stands (fun _ : Unit => True) (fun _ => ExprAt.fits L.count T.look (T.fits L.count) e () ())
        (Rel M L X a (ExprAt.eval T.look e ()) r.1) (FRel M L X a (ExprAt.eval T.look e ()) · r.1) (X.Holds M r.2)
  | .site .., _, _ => True

def entryCode {k : Nat} (gs : { gs : GlobalsIn L T.toSignatures k t // ∀ M, GlobalsOk (T := T) M gs }) :
    (s : Signature) → (d : s.Def T.toSignatures k) →
    Build t fun u => { c : (entryCoded L s).Code // (entryCoded L s).Valid u c ∧ ∀ M, EntryOk (T := T) (L := L) M u s d c }
  | .global _ _, e =>
    let r := encode (Nat.le_refl k) e gs.1 .nil
    ⟨r.tab, r.le, ⟨r.val.map fun o => (o.1.val, o.2.tm), by
      rintro o ho
      cases h : r.val with
      | error _ => rw [h] at ho; cases ho
      | ok o => rw [h] at ho; cases ho; exact ⟨o.1.valid, o.2.valid⟩, by
      rintro M o ho
      cases h : r.val with
      | error _ => rw [h] at ho; cases ho
      | ok o => rw [h] at ho; cases ho; exact (encode_ok e (gs.2 M) .nil _ (.refl _) o h () trivial).along id fun _ _ => trivial⟩⟩
  | .site .., _ => .pure ⟨(), trivial, fun _ => trivial⟩

theorem GlobalsOk.push {M : SolverModel} {n : Nat} {gs : GlobalsIn L T.toSignatures n t} (hg : GlobalsOk (T := T) M gs) (s : Signature)
    (hs : T.signatures[n]? = some s) {c : (entryCoded L s).Code} (hv : (entryCoded L s).Valid t c)
    (hc : EntryOk (T := T) M t s (T.code.define n s hs) c) :
    GlobalsOk (T := T) (n := n + 1) M ⟨gs.val.push s hs c, GlobalCodes.valid_push gs.valid hv⟩ := by
  intro m a g hn r e
  rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn' | hp
  · refine hg m a g hn' r ?_
    rw [← e]
    have e' : (gs.val.push s hs c).entry g.2 hn = gs.val.entry g.2 hn' :=
      GlobalCodes.entry_of _ _ _ ((Vector.getElem_push_lt hn').trans (gs.val.entry_spec g.2 hn'))
    unfold globalCode
    split <;> rename_i h1 <;> split <;> rename_i h2 <;> cases h1.symm.trans (e'.symm.trans h2) <;> rfl
  · subst hp
    obtain rfl : s = .global g.1 a := Option.some.inj (hs.symm.trans g.2.getElem?_place)
    have e' : (gs.val.push _ hs c).entry g.2 hn = c := GlobalCodes.entry_of _ _ _ Vector.getElem_push_eq
    unfold globalCode at e
    split at e <;> rename_i o h1
    · cases e
      rw [Program.look, Program.fits]
      exact hc _ (e'.symm.trans h1)
    · cases e

/-- The codes of the first `n` definitions, each global's standing for its value exactly where it fits. -/
def _root_.Tazuna.Ir.Program.globalCodes (T : Program) (L : Layout) : (n : Nat) → n ≤ T.size → {t : TermTable} →
    Build t fun u => { gs : GlobalsIn L T.toSignatures n u // ∀ M, GlobalsOk (T := T) M gs }
  | 0, _, _ => .pure ⟨⟨.nil, nofun⟩, fun _ _ _ _ hn => nomatch hn⟩
  | n + 1, h, _ => (T.globalCodes L n (Nat.le_of_succ_le h)).bind fun _ gs =>
    have hs : T.signatures[n]? = some T.signatures[n] := Array.getElem?_eq_getElem h
    (entryCode gs _ (T.code.define n _ hs)).bind fun h1 c =>
    .pure ⟨⟨gs.1.val.push _ hs c.1, GlobalCodes.valid_push (gs.1.lift h1).valid c.2.1⟩, fun M =>
        ((gs.2 M).lift h1).push _ hs c.2.1 (c.2.2 M)⟩

/-- What `gs` is in `X`: the codes of the program's own globals, built in a table that `X` keeps. A layout's handlers all read one table. -/
def IsGlobalTable (L : Layout) (T : Program) (X : TermTable) (gs : GlobalCodes L T.toSignatures T.size) : Prop :=
  ∃ t0 : TermTable, (T.globalCodes L T.size (Nat.le_refl _) (t := t0)).tab.Le X ∧
    gs = (T.globalCodes L T.size (Nat.le_refl _) (t := t0)).val.1.val

instance : Stays (IsGlobalTable L T) := ⟨fun ⟨t0, h, e⟩ hle => ⟨t0, h.trans hle, e⟩⟩

abbrev GlobalTable (L : Layout) (T : Program) (t : TermTable) := In (IsGlobalTable L T) t

def _root_.Tazuna.Ir.Program.globalTable (T : Program) (L : Layout) : Build t (GlobalTable L T) :=
  let r := T.globalCodes L T.size (Nat.le_refl _)
  ⟨r.tab, r.le, ⟨r.val.1.val, t, .refl _, rfl⟩⟩

def GlobalTable.codes (gs : GlobalTable L T t) : GlobalsIn L T.toSignatures T.size t :=
  ⟨gs.val, by obtain ⟨_, hle, e⟩ := gs.valid; rw [e]; exact Stays.le (In.valid _) hle⟩

theorem GlobalTable.ok (gs : GlobalTable L T t) (M : SolverModel) : GlobalsOk (T := T) M gs.codes := by
  obtain ⟨val, t0, hle, rfl⟩ := gs
  exact ((T.globalCodes L T.size (Nat.le_refl _) (t := t0)).val.2 M).lift hle

/-- An environment's codes, or the gap of a value the layout holds no term of. -/
def envCodes : (Γ : List Ty) → Ty.isStructureFrees T Γ = true → Ty.holdsFns T Γ = false → (ρ : Ty.dens T Γ) → {t : TermTable} →
    BuildE t fun u => { σ : CodesIn L Γ u // ∀ M, Rels M L u Γ ρ σ.val }
  | [], _, _, _, _ => .pure (.ok ⟨.nil, fun _ => trivial⟩)
  | a :: Γ, hd, hf, (x, xs), _ => bindE (orGap (lacks T a) (embedT L a x)) fun _ y =>
    bindE (envCodes Γ (isStructureFrees_cons hd).2 (holdsFns_cons hf).2 xs) fun h ys =>
    .pure (.ok ⟨.cons (.ofTerm (Ty.termCoded_of_isStructureFree (isStructureFrees_cons hd).1 (holdsFns_cons hf).1) (y.1.lift h)) ys.1,
      fun M => ⟨(rel_ofTerm (.refl _)).2 ((y.1.den_at h M).symm ▸ y.2 M), ys.2 M⟩⟩)

/-- A site's body at codes of its environment. -/
def siteCode (gs : GlobalTable L T t) {Γ : List Ty} {a : Ty} (s : T.Site Γ a) (σ : CodesIn L Γ t) : BuildE t (CondIn L a) :=
  encode (Nat.le_of_lt s.2.place_lt) (T.code.site s).body gs.codes σ

theorem siteCode_ok {M : SolverModel} (gs : GlobalTable L T t) {Γ : List Ty} {a : Ty} (s : T.Site Γ a) (σ : CodesIn L Γ t) :
    KeepsOk (siteCode gs s σ) (ExprOk M σ (ExprAt.eval T.look (T.code.site s).body)
      (ExprAt.fits L.count T.look (T.fits L.count) (T.code.site s).body)) :=
  encode_ok (T.code.site s).body (gs.ok M) σ

/-- The codes of a definition's parameters, the `j`-th `.param (i + j)`. -/
def paramCodes : (ps : List Ty) → ps.all Ty.termCoded = true → (i : Nat) → {t : TermTable} →
    Build t fun u => { σ : CodesIn L ps u // ∀ (M : SolverModel) (xs : Ty.dens T ps) vals,
      (∀ j v, vals[j]? = some v → M.params (i + j) = v) → RelVs L ps xs vals → Rels M L u ps xs σ.val }
  | [], _, _, _ => .pure ⟨.nil, fun _ _ _ _ _ => trivial⟩
  | a :: ts, h, i, _ => ((G.param (L.sort a) i).sure (P := fun x => ∀ M, x.den M = M.params i) (G.param_den i)).bind fun _ x =>
    (paramCodes ts (all_termCoded_cons h).2 (i + 1)).bind fun h' ys =>
    .pure ⟨.cons (.ofTerm (all_termCoded_cons h).1 (x.1.lift h')) ys.1, fun M ⟨y, ys'⟩ vals hp hr => by
      obtain ⟨w, ws, rfl, hw, hws⟩ := hr
      refine ⟨(rel_ofTerm (.refl _)).2 ?_, ys.2 M ys' ws (fun j v hj => ?_) hws⟩
      · rw [show TermTable.den _ M (x.1.lift h').id = _ from (x.1.den_at h' M).trans (x.2 M), show i = i + 0 from rfl, hp 0 w rfl]; exact hw
      · rw [show i + 1 + j = i + (j + 1) by omega]; exact hp (j + 1) v hj⟩

/-- A closure's body at its environment's codes: a function's code, which each argument can still make fail. -/
def _root_.Tazuna.Ir.Closure.body (gs : GlobalTable L T t) {a : Ty} (f : Closure T a) : BuildE t (CondIn L a) :=
  bindE (envCodes f.Γ f.source.hΓ f.source.hF (Ty.up _ f.source.hΓ f.env)) fun h σ => siteCode (gs.lift h) f.source σ.1

theorem _root_.Tazuna.Ir.Closure.body_ok (gs : GlobalTable L T t) {a : Ty} (f : Closure T a) (M : SolverModel) :
    KeepsOk (f.body gs) fun X o => (X.Holds M o.2.tm ↔ (f.fits L.count).1) ∧
      (X.Holds M o.2.tm → Rel M L X a f.eval o.1.val ∧ FRel M L X a f.eval (f.fits L.count).2 o.1.val) :=
  .bind .trivial fun h σ _ => (siteCode_ok (M := M) (gs.lift h) f.source σ.1).mono fun _ _ _ h => by
    obtain ⟨hr, hk⟩ := h _ (σ.2 M)
    obtain ⟨h1, h2⟩ := hk (Fittings.dflt _) (frels_of_notFn (notFn_of_holdsFns f.source.hF) _ _ _)
    exact ⟨h1, fun hh => ⟨hr hh, h2 hh⟩⟩

/-- A site's function as one definition of the script: its result, its environment's fitting condition and its
application's, each a body over the environment's values as the first parameters and the arguments after them. A
question calls it with a captured environment, so the body is encoded once however many requests capture one. -/
structure SiteDef (T : Signatures) (L : Layout) (Γ ps : List Ty) (r : Ty) where
  hΓ : Ty.isStructureFrees T Γ = true
  hF : Ty.holdsFns T Γ = false
  hps : termsCoded ps
  hr : r.termCoded = true
  out : Tm (L.sort r)
  fits : Tm .bool
  appFits : Tm .bool

/-- The last argument's constructor arms of a definition's result `out` and condition `fits`. -/
def lastArms (L : Layout) (tt : Ir.TypeTable) {s : SmtSort} (ss : List SmtSort) (out : TmIn t s) (fits : TmIn t .bool) :
    Build t (In (α := Option (LastArms ss out.tm fits.tm)) fun X o => ∀ A, o = some A → A.Ok X) :=
  match h : ss.getLast? with
  | some (.dt e) =>
    match L.types[e]? >>= L.datatype? tt with
    | some dt =>
      if 2 ≤ dt.ctors.length then
        (G.armsOf out ss.dropLast e dt.ctors).bind fun h1 o =>
        (G.armsOf (fits.lift h1) ss.dropLast e dt.ctors).bind fun h2 f =>
        .pure ⟨some ⟨ss.dropLast, e, by obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 h; simp, o.val, f.val⟩,
          fun _ hA => by cases hA; exact ⟨o.valid.le h2, f.valid⟩⟩
      else .pure ⟨none, nofun⟩
    | none => .pure ⟨none, nofun⟩
  | _ => .pure ⟨none, nofun⟩

/-- A top-level handler as one definition of the script: its result and its application's fitting condition, each a
body over the arguments as parameters, and its closure's fitting condition, which reads no argument. Everything that
can have no terms failed in building it, so a question applies it without failing. -/
structure HandlerDef (L : Layout) (ps : List Ty) (r : Ty) where
  hps : termsCoded ps
  hr : r.termCoded = true
  out : Tm (L.sort r)
  fits : Tm .bool
  appFits : Tm .bool
  arms : Option (LastArms (ps.map L.sort) out appFits)

/-- A handler's definition built in `X`: its terms and its arms. -/
structure HandlerDef.Built {ps : List Ty} {r : Ty} (X : TermTable) (d : HandlerDef L ps r) : Prop where
  out : d.out.Valid X
  fits : d.fits.Valid X
  appFits : d.appFits.Valid X
  arms : ∀ A, d.arms = some A → A.Ok X

theorem HandlerDef.Built.le {ps : List Ty} {r : Ty} {X X' : TermTable} {d : HandlerDef L ps r} (h : d.Built X)
    (hle : X.Le X') : d.Built X' :=
  ⟨h.out.le hle, h.fits.le hle, h.appFits.le hle, fun A hA => (h.arms A hA).le hle⟩

open TermTable

def _root_.Tazuna.Ir.Fun.appFits (S : Ty → Nat) {ps : List Ty} {r : Ty} (f : Fun T (.fn ps r))
    (xs : (Ty.tuple ps).den0 T) : Prop :=
  ((f.fits S).2 (Ty.up _ f.args_isStructureFree xs) (Fittings.dflt ps)).1

def _root_.Tazuna.Ir.RequestFun.appFits (S : Ty → Nat) {ps : List Ty} {r : Ty} (f : RequestFun T ps r)
    (xs : (Ty.tuple ps).den0 T) : Prop :=
  ((f.fits S).2 (Ty.up _ f.hps xs) (Fittings.dflt ps)).1

/-- What a handler's definition built in `X` means for the closure `f`: its closure's condition is exact for `f`'s
fitting, and where that holds, in a model whose parameters are values related to arguments `xs`, its application
condition is exact for `f`'s at `xs` and, where that holds, its result relates to `f xs`. -/
structure HandlerDef.Ok {ps : List Ty} {r : Ty} (X : TermTable) (f : Closure T (.fn ps r))
    (d : HandlerDef L ps r) : Prop where
  built : d.Built X
  means : ∀ M, (X.Holds M d.fits ↔ (f.fits L.count).1) ∧ (X.Holds M d.fits → ∀ xs vals, RelVs L ps xs vals →
    (X.Holds (M.at vals) d.appFits ↔ ((f.fits L.count).2 xs (Fittings.dflt ps)).1) ∧
    (X.Holds (M.at vals) d.appFits → RelV L r (f.eval xs) (X.den (M.at vals) d.out.id)))

theorem HandlerDef.Ok.le {ps : List Ty} {r : Ty} {X X' : TermTable} {f : Closure T (.fn ps r)}
    {d : HandlerDef L ps r} (h : d.Ok X f) (hle : X.Le X') : d.Ok X' f := by
  obtain ⟨hb, hm⟩ := h
  refine ⟨hb.le hle, fun M => ?_⟩
  have e1 := Holds.le hle (M := M) hb.fits.1
  refine ⟨e1.trans (hm M).1, fun hh xs vals hv => ?_⟩
  have e2 := Holds.le hle (M := M.at vals) hb.appFits.1
  obtain ⟨a, b⟩ := (hm M).2 (e1.1 hh) xs vals hv
  exact ⟨e2.trans a, fun h => by rw [den_le hle _ hb.out.1]; exact b (e2.1 h)⟩

/-- A site's definition built in `X`. -/
structure SiteDef.Built {Γ ps : List Ty} {r : Ty} (X : TermTable) (d : SiteDef T L Γ ps r) : Prop where
  out : d.out.Valid X
  fits : d.fits.Valid X
  appFits : d.appFits.Valid X

theorem SiteDef.Built.le {Γ ps : List Ty} {r : Ty} {X X' : TermTable} {d : SiteDef T L Γ ps r} (h : d.Built X)
    (hle : X.Le X') : d.Built X' :=
  ⟨h.out.le hle, h.fits.le hle, h.appFits.le hle⟩

/-- What a site's definition built in `X` means for the site `s`: in a model whose parameters are values related to
an environment `env` and then to arguments `xs`, its environment condition is exact for the closure's fitting at
`env`, and where that holds, its application condition is exact for the closure's at `xs` and, where that holds, its
result relates to the closure's at `xs`. -/
structure SiteDef.Ok {Γ ps : List Ty} {r : Ty} (X : TermTable) (s : StructureFreeSite T Γ (.fn ps r))
    (d : SiteDef T L Γ ps r) : Prop where
  built : d.Built X
  means : ∀ (M : SolverModel) (env : (Ty.tuple Γ).den0 T) (vs : List Val) (xs : Ty.dens T ps) (ws : List Val),
    RelVs L Γ (Ty.up _ s.source.hΓ env) vs → RelVs L ps xs ws →
    (X.Holds (M.at (vs ++ ws)) d.fits ↔ ((s.fn env).fits L.count).1) ∧
    (X.Holds (M.at (vs ++ ws)) d.fits →
    (X.Holds (M.at (vs ++ ws)) d.appFits ↔ (((s.fn env).fits L.count).2 xs (Fittings.dflt ps)).1) ∧
    (X.Holds (M.at (vs ++ ws)) d.appFits → RelV L r ((s.fn env).eval xs) (X.den (M.at (vs ++ ws)) d.out.id)))

theorem SiteDef.Ok.le {Γ ps : List Ty} {r : Ty} {X X' : TermTable} {s : StructureFreeSite T Γ (.fn ps r)}
    {d : SiteDef T L Γ ps r} (h : d.Ok X s) (hle : X.Le X') : d.Ok X' s := by
  obtain ⟨hb, hm⟩ := h
  refine ⟨hb.le hle, fun M env vs xs ws hv hw => ?_⟩
  have e1 := Holds.le hle (M := M.at (vs ++ ws)) hb.fits.1
  have e2 := Holds.le hle (M := M.at (vs ++ ws)) hb.appFits.1
  obtain ⟨a, b⟩ := hm M env vs xs ws hv hw
  exact ⟨e1.trans a, fun h => ⟨e2.trans (b (e1.1 h)).1, fun h' => by
    rw [den_le hle _ hb.out.1]; exact (b (e1.1 h)).2 (e2.1 h')⟩⟩

/-- The handler's definition: its closure's body encoded at the parameters' codes, or the gap it has. -/
def _root_.Tazuna.Ir.Closure.define (gs : GlobalTable L T t) {ps : List Ty} {r : Ty} (f : Closure T (.fn ps r)) (hps : ps.all Ty.termCoded = true)
    (hr : r.termCoded = true) : BuildE t (In fun X (d : HandlerDef L ps r) => d.Ok X f) :=
  sure (bindE (f.body gs) fun _ s => (paramCodes ps hps 0).bind fun h1 xs => bindE ((s.1.up h1).app xs.1) fun _ o =>
      let out := o.1.term hr
      (lastArms L T (ps.map L.sort) out o.2).bind fun _ A => .pure (.ok ⟨termsCoded_of_all hps, hr, out.tm, s.2.tm, o.2.tm, A.val⟩))
    (.bind (KeepsOk.forall fun M => f.body_ok gs M) fun hs s hsc => .after fun h1 xs =>
      .bind (KeepsOk.forall fun M => app_keeps (T := T) (M := M) (s.1.up h1) xs.1) fun h2 o ho =>
      .after fun h3 A X hX d hd => by
        cases hd
        refine ⟨⟨(o.1.term hr).valid.le (by le_chain), s.2.valid.le (by le_chain), o.2.valid.le (by le_chain), fun B e => (A.valid B e).le hX⟩, fun M => ?_⟩
        refine ⟨(hsc X (by le_chain) M).1, fun hh xs' vals hv => ?_⟩
        have hh := (hsc _ (.refl _) (M.at vals)).2 ((hsc _ (.refl _) (M.at vals)).1.2 ((hsc X (by le_chain) M).1.1 hh))
        have hrels := xs.2 (M.at vals) xs' vals (fun j v hj => by rw [Nat.zero_add]; exact SolverModel.at_params M hj) hv
        obtain ⟨hR, hF⟩ := ho X (by le_chain) (M.at vals) f.eval xs' (hh.1.le h1) hrels
        obtain ⟨e1, -⟩ := hF ((f.fits L.count).2, Fittings.dflt ps) ⟨hh.2.le h1, frels_of_notFn (fun a ha => Ty.notFn_of_termCoded (termsCoded_of_all hps a ha)) _ _ _⟩
        exact ⟨e1, fun h => (rel_term hr _ (by le_chain)).1 (hR h)⟩)

/-- The site's definition: its body encoded at the parameters' codes, or the gap the body has. -/
def _root_.Tazuna.Ir.StructureFreeSite.define (gs : GlobalTable L T t) {Γ ps : List Ty} {r : Ty} (s : StructureFreeSite T Γ (.fn ps r))
    (hps : ps.all Ty.termCoded = true) (hr : r.termCoded = true) : BuildE t (In fun X (d : SiteDef T L Γ ps r) => d.Ok X s) :=
  sure ((paramCodes Γ (all_termCoded_of_env s.source.hΓ s.source.hF) 0).bind fun h0 σ => bindE (siteCode (gs.lift h0) s.source σ.1) fun _ f =>
      (paramCodes ps hps Γ.length).bind fun h2 xs => bindE ((f.1.up h2).app xs.1) fun _ o =>
      .pure (.ok ⟨s.source.hΓ, s.source.hF, termsCoded_of_all hps, hr, (o.1.term hr).tm, f.2.tm, o.2.tm⟩))
    (.after fun {u0} h0 σ =>
      .bind (KeepsOk.forall fun M => siteCode_ok (M := M) (gs.lift h0) s.source σ.1) fun h1 f hf =>
      .after fun h2 xs =>
      .bind (KeepsOk.forall fun M => app_keeps (T := T) (M := M) (f.1.up h2) xs.1) fun h3 o ho X hX d hd => by
        cases hd
        refine ⟨⟨(o.1.term hr).valid.le hX, f.2.valid.le (by le_chain), o.2.valid.le hX⟩, fun M env vs xs' ws hv hw => ?_⟩
        have hlen := relVs_length _ _ hv
        have hρ := σ.2 (M.at (vs ++ ws)) _ vs (fun j v hj => by
          rw [Nat.zero_add]
          exact SolverModel.at_params M (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1]; exact hj)) hv
        have hrels := xs.2 (M.at (vs ++ ws)) xs' ws (fun j v hj => SolverModel.at_params M (by
          rw [List.getElem?_append_right (by omega), show Γ.length + j - vs.length = j by omega]; exact hj)) hw
        have nf := frels_of_notFn (M := M.at (vs ++ ws)) (X := u0) (notFn_of_holdsFns s.source.hF)
            (Ty.up _ s.source.hΓ env) (Fittings.dflt Γ) σ.1.val
        have e0 := ((hf X (by le_chain) (M.at (vs ++ ws)) _ hρ).2 _ nf).1
        obtain ⟨hr1, hk1⟩ := hf _ (.refl _) (M.at (vs ++ ws)) _ hρ
        refine ⟨e0, fun hh => ?_⟩
        have hh1 := (hk1 _ nf).1.2 (e0.1 hh)
        obtain ⟨hR, hF⟩ := ho X hX (M.at (vs ++ ws)) _ xs' ((hr1 hh1).le h2) hrels
        obtain ⟨e1, -⟩ := hF (_, Fittings.dflt ps) ⟨((hk1 _ nf).2 hh1).le h2, frels_of_notFn (fun a ha => Ty.notFn_of_termCoded (termsCoded_of_all hps a ha)) _ _ _⟩
        exact ⟨e1, fun h => (rel_term hr _ hX).1 (hR h)⟩)

/-- A reaction's `react` defined once. -/
abbrev ReactionDef (L : Layout) {d e : Ty} (_ : ReactionV T d e) := HandlerDef L [Ty.reactionContext d, e] (.list (.dsl .request [e]))

end

section
variable {L : Layout}

theorem CodesIn.terms_sorts : {ts : List Ty} → {h : termsCoded ts} → {t : TermTable} → {c : CodesIn L ts t} →
    (c.terms ts h).val.map (·.1) = ts.map L.sort
  | [], _, _, _ => rfl
  | _ :: _, _, _, ⟨(_, _), _⟩ => congrArg (_ :: ·) CodesIn.terms_sorts

/-- The codes of one argument. -/
def CodeIn.single {a : Ty} {t : TermTable} (c : CodeIn L a t) : CodesIn L [a] t := .cons c .nil

/-- A term built as `body` read at `as` stays that. -/
theorem _root_.Tazuna.Smt.Build.keeps_at {t : TermTable} {s : SmtSort} {x : Build t (TmIn · s)} {body : Tm s} (hb : body.Valid t)
    (as : ArgsIn t) (h : ∀ M, x.den M = t.den (M.at (t.dens M as.val)) body.id) :
    x.Keeps fun X r => ∀ M, X.den M r.id = X.den (M.at (X.dens M as.val)) body.id := fun X hX M => by
  have hle := x.le.trans hX
  rw [TmIn.den_at _ hX, Build.val_den, h, TermTable.dens_le hle M as.valid, TermTable.den_le hle _ hb.1]

open TermTable

/-- What a call builds in `u`: the result `o` and the application's condition `c`, each the definition's read at the arguments, whichever
arm it takes. -/
abbrev CallMeans (X : TermTable) {t u : TermTable} {s : SmtSort} (out : Tm s) (appFits : Tm .bool) (as : ArgsIn t) (o : TmIn u s) (c : TmIn u .bool) : Prop :=
  ∀ M, X.den M o.id = X.den (M.at (X.dens M as.val)) out.id ∧ X.den M c.id = X.den (M.at (X.dens M as.val)) appFits.id

section
variable {ps : List Ty} {r : Ty} {d : HandlerDef L ps r} {X0 t : TermTable}

/-- The handler applied to `xs`: its result and its application's fitting condition, each through the arm of the last
argument's constructor where the argument builds one. -/
def HandlerDef.call (hd : d.Built X0) (h0 : X0.Le t) (xs : CodesIn L ps t) :
    Build t fun u => CodeIn L r u × TmIn u .bool :=
  let as := xs.terms ps d.hps
  have hd := hd.le h0
  match hA : d.arms with
  | some A =>
    have h := hd.arms A hA
    have hs := CodesIn.terms_sorts (c := xs) (h := d.hps)
    (LastArms.callOut h as hs).bind fun h1 o =>
    (LastArms.callFits (h.le h1) (as.lift h1) hs).bind fun h2 f =>
    .pure (CodeIn.ofTerm d.hr (o.lift h2), f)
  | none =>
    (G.call ⟨d.out.id, hd.out⟩ as).bind fun h1 o =>
    (G.leafCall ⟨d.appFits.id, hd.appFits.le h1⟩ (as.lift h1)).bind fun h2 f =>
    .pure (CodeIn.ofTerm d.hr (o.lift h2), f)

/-- `call` with its result's branches and constructors built at the call (`G.openRes`): the same value, whose
constructors a reader of its fields sees. -/
def HandlerDef.callOpen (hd : d.Built X0) (h0 : X0.Le t) (xs : CodesIn L ps t) :
    Build t fun u => CodeIn L r u × TmIn u .bool :=
  (HandlerDef.call hd h0 xs).bind fun _ oc =>
  (G.openRes (CodeIn.term d.hr oc.1)).bind fun h2 o => .pure (CodeIn.ofTerm d.hr o, oc.2.lift h2)

theorem HandlerDef.call_keeps (hd : d.Built X0) (h0 : X0.Le t) (xs : CodesIn L ps t) :
    (HandlerDef.call hd h0 xs).Keeps fun X o =>
      CallMeans X d.out d.appFits (xs.terms ps d.hps) (o.1.term d.hr) o.2 := by
  unfold HandlerDef.call
  have hd' := hd.le h0
  dsimp only
  split
  · rename_i A hA
    have h := hd'.arms A hA
    refine .bind (Build.keeps_at hd'.out _ (LastArms.callOut_den h _ _)) fun h1 _ ho => ?_
    refine .bind (Build.keeps_at (hd'.appFits.le h1) _ (LastArms.callFits_den (h.le h1) _ _)) fun h2 _ hf =>
      fun X hX M => ⟨?_, hf X hX M⟩
    exact (congrArg (fun y => X.den M (TmIn.id y)) (CodeIn.term_ofTerm d.hr _)).trans (ho X (by le_chain) M)
  · refine .bind (Build.keeps_at hd'.out _ (G.call_den _ _)) fun h1 _ ho => ?_
    refine .bind (Build.keeps_at (hd'.appFits.le h1) _ (G.leafCall_den _ _)) fun h2 f hf =>
      fun X hX M => ⟨?_, hf X hX M⟩
    exact (congrArg (fun y => X.den M (TmIn.id y)) (CodeIn.term_ofTerm d.hr _)).trans (ho X (by le_chain) M)

theorem HandlerDef.callOpen_keeps (hd : d.Built X0) (h0 : X0.Le t) (xs : CodesIn L ps t) :
    (HandlerDef.callOpen hd h0 xs).Keeps fun X o =>
      CallMeans X d.out d.appFits (xs.terms ps d.hps) (o.1.term d.hr) o.2 :=
  .bind (HandlerDef.call_keeps hd h0 xs) fun _ oc hoc =>
  .bind (G.openRes_keeps (CodeIn.term d.hr oc.1)) fun h2 _ ho X hX M =>
    ⟨((congrArg (fun y => X.den M (TmIn.id y)) (CodeIn.term_ofTerm d.hr _)).trans (ho X hX M)).trans
      (hoc X (by le_chain) M).1, (hoc X (by le_chain) M).2⟩

/-- Where the closure's condition holds, for arguments related to the call's codes, its application condition is exact for the
closure's at them and, where that holds, its result relates to the closure's. -/
theorem HandlerDef.Ok.call_means {u X : TermTable} {f : Closure T (.fn ps r)} (hd : d.Ok X0 f) (h0 : X0.Le t) (hX : t.Le X) {xs : CodesIn L ps t}
    {o : CodeIn L r u} {c : TmIn u .bool} (hu : u.Le X) (h : CallMeans X d.out d.appFits (xs.terms ps d.hps) (o.term d.hr) c) :
    ∀ M, X0.Holds M d.fits → ∀ vs, Rels M L t ps vs xs.val →
      (X.Holds M c.tm ↔ ((f.fits L.count).2 vs (Fittings.dflt ps)).1) ∧ (X.Holds M c.tm → Rel M L X r (f.eval vs) o.val) := by
  intro M hh vs hvs
  have hl := h0.trans hX
  obtain ⟨e1, e2⟩ := ((hd.le hl).means M).2 ((Holds.le hl hd.built.fits.1).2 hh) vs _ (rels_terms (h := d.hps) hX (hvs.le hX))
  have hf : X.Holds M c.tm ↔ X.Holds (M.at (X.dens M (xs.terms ps d.hps).val)) d.appFits := by
    simp only [Holds]; exact (congrArg (Val.toBool · = true) (h M).2).to_iff
  exact ⟨hf.trans e1, fun hc => (rel_term d.hr _ hu).2 ((h M).1 ▸ e2 (hf.1 hc))⟩

theorem HandlerDef.call_exact {f : Closure T (.fn ps r)} (hd : d.Ok X0 f) (h0 : X0.Le t) (xs : CodesIn L ps t) :
    (HandlerDef.call hd.built h0 xs).Keeps fun Y o => ∀ M, X0.Holds M d.fits → ∀ vs, Rels M L t ps vs xs.val →
      (Y.Holds M o.2.tm ↔ ((f.fits L.count).2 vs (Fittings.dflt ps)).1) ∧
      (Y.Holds M o.2.tm → Rel M L Y r (f.eval vs) o.1.val) :=
  (HandlerDef.call_keeps hd.built h0 xs).mono fun _ hY h => hd.call_means h0 ((Build.le _).trans hY) hY h

theorem HandlerDef.callOpen_exact {f : Closure T (.fn ps r)} (hd : d.Ok X0 f) (h0 : X0.Le t) (xs : CodesIn L ps t) :
    (HandlerDef.callOpen hd.built h0 xs).Keeps fun Y o => ∀ M, X0.Holds M d.fits → ∀ vs, Rels M L t ps vs xs.val →
      (Y.Holds M o.2.tm ↔ ((f.fits L.count).2 vs (Fittings.dflt ps)).1) ∧
      (Y.Holds M o.2.tm → Rel M L Y r (f.eval vs) o.1.val) :=
  (HandlerDef.callOpen_keeps hd.built h0 xs).mono fun _ hY h => hd.call_means h0 ((Build.le _).trans hY) hY h

end

/-- What a call of a site's definition builds: the result, the environment's and the application's conditions, each
the definition's read at the arguments. -/
abbrev SiteCallMeans (X : TermTable) {t u : TermTable} {s : SmtSort} (out : Tm s) (fits appFits : Tm .bool) (as : ArgsIn t) (o : TmIn u s)
    (c1 c2 : TmIn u .bool) : Prop :=
  ∀ M, X.den M o.id = X.den (M.at (X.dens M as.val)) out.id ∧ X.den M c1.id = X.den (M.at (X.dens M as.val)) fits.id ∧
    X.den M c2.id = X.den (M.at (X.dens M as.val)) appFits.id

section
variable {Γ ps : List Ty} {r : Ty} {d : SiteDef T L Γ ps r} {X0 t : TermTable}

/-- A call's arguments: the environment's codes, then the arguments'. -/
def SiteDef.args (d : SiteDef T L Γ ps r) (σ : CodesIn L Γ t) (xs : CodesIn L ps t) : ArgsIn t :=
  let as := σ.terms Γ (termsCoded_of_all (all_termCoded_of_env d.hΓ d.hF))
  let bs := xs.terms ps d.hps
  ⟨as.val ++ bs.val, fun x hx => (List.mem_append.1 hx).elim (as.valid x) (bs.valid x)⟩

/-- The site's function at the environment `σ` applied to `xs`: its result, its environment's fitting condition, and
its application's. -/
def SiteDef.call (hd : d.Built X0) (h0 : X0.Le t) (σ : CodesIn L Γ t) (xs : CodesIn L ps t) :
    Build t fun u => CodeIn L r u × TmIn u .bool × TmIn u .bool :=
  let as := d.args σ xs
  have hd := hd.le h0
  (G.call ⟨d.out.id, hd.out⟩ as).bind fun h1 o =>
  (G.leafCall ⟨d.fits.id, hd.fits.le h1⟩ (as.lift h1)).bind fun h2 f =>
  (G.leafCall ⟨d.appFits.id, hd.appFits.le (by le_chain)⟩ (as.lift (by le_chain))).bind fun h3 g =>
  .pure (CodeIn.ofTerm d.hr (o.lift (by le_chain)), f.lift h3, g)

/-- `call` with its result opened, as `HandlerDef.callOpen`. -/
def SiteDef.callOpen (hd : d.Built X0) (h0 : X0.Le t) (σ : CodesIn L Γ t) (xs : CodesIn L ps t) :
    Build t fun u => CodeIn L r u × TmIn u .bool × TmIn u .bool :=
  (SiteDef.call hd h0 σ xs).bind fun _ oc =>
  (G.openRes (CodeIn.term d.hr oc.1)).bind fun h2 o =>
  .pure (CodeIn.ofTerm d.hr o, oc.2.1.lift h2, oc.2.2.lift h2)

theorem SiteDef.call_keeps (hd : d.Built X0) (h0 : X0.Le t) (σ : CodesIn L Γ t) (xs : CodesIn L ps t) :
    (SiteDef.call hd h0 σ xs).Keeps fun X o =>
      SiteCallMeans X d.out d.fits d.appFits (d.args σ xs) (o.1.term d.hr) o.2.1 o.2.2 := by
  have hd' := hd.le h0
  unfold SiteDef.call
  refine .bind (Build.keeps_at hd'.out _ (G.call_den _ _)) fun h1 _ ho => ?_
  refine .bind (Build.keeps_at (hd'.fits.le h1) _ (G.leafCall_den _ _)) fun h2 f hf => ?_
  refine .bind (Build.keeps_at (hd'.appFits.le (by le_chain)) _ (G.leafCall_den _ _)) fun h3 _ hg =>
    fun X hX M => ⟨?_, hf X (by le_chain) M, hg X hX M⟩
  exact (congrArg (fun y => X.den M (TmIn.id y)) (CodeIn.term_ofTerm d.hr _)).trans (ho X (by le_chain) M)

theorem SiteDef.callOpen_keeps (hd : d.Built X0) (h0 : X0.Le t) (σ : CodesIn L Γ t) (xs : CodesIn L ps t) :
    (SiteDef.callOpen hd h0 σ xs).Keeps fun X o =>
      SiteCallMeans X d.out d.fits d.appFits (d.args σ xs) (o.1.term d.hr) o.2.1 o.2.2 :=
  .bind (SiteDef.call_keeps hd h0 σ xs) fun _ oc hoc =>
  .bind (G.openRes_keeps (CodeIn.term d.hr oc.1)) fun h2 _ ho X hX M =>
    ⟨((congrArg (fun y => X.den M (TmIn.id y)) (CodeIn.term_ofTerm d.hr _)).trans (ho X hX M)).trans
      (hoc X (by le_chain) M).1, (hoc X (h2.trans hX) M).2⟩

/-- For an environment and arguments related to the call's codes, its environment condition is exact for the closure's fitting, and where
that holds, its application condition for the closure's at the arguments and, where that holds, its result relates to the closure's. -/
theorem SiteDef.Ok.call_means {u X : TermTable} {s : StructureFreeSite T Γ (.fn ps r)} (hd : d.Ok X0 s) (h0 : X0.Le t) (hX : t.Le X)
    {σ : CodesIn L Γ t} {xs : CodesIn L ps t} {o : CodeIn L r u} {c1 c2 : TmIn u .bool} (hu : u.Le X)
    (h : SiteCallMeans X d.out d.fits d.appFits (d.args σ xs) (o.term d.hr) c1 c2) :
    ∀ M env, Rels M L t Γ (Ty.up _ s.source.hΓ env) σ.val → ∀ vs, Rels M L t ps vs xs.val →
      (X.Holds M c1.tm ↔ ((s.fn env).fits L.count).1) ∧
      (X.Holds M c1.tm → (X.Holds M c2.tm ↔ (((s.fn env).fits L.count).2 vs (Fittings.dflt ps)).1)) ∧
      (X.Holds M c1.tm → X.Holds M c2.tm → Rel M L X r ((s.fn env).eval vs) o.val) := by
  intro M env hρ vs hvs
  obtain ⟨h1, h2, h3⟩ := h M
  rw [show X.dens M (d.args σ xs).val = _ ++ _ from TermTable.dens_append _ _ _ _] at h1 h2 h3
  obtain ⟨e1, e2⟩ := (hd.le (h0.trans hX)).means M env _ vs _
    (rels_terms (h := termsCoded_of_all (all_termCoded_of_env d.hΓ d.hF)) hX (hρ.le hX)) (rels_terms (h := d.hps) hX (hvs.le hX))
  have f1 := (congrArg (Val.toBool · = true) h2).to_iff
  have f2 := (congrArg (Val.toBool · = true) h3).to_iff
  exact ⟨f1.trans e1, fun h' => f2.trans (e2 (f1.1 h')).1, fun h' h'' => (rel_term d.hr _ hu).2 (h1 ▸ (e2 (f1.1 h')).2 (f2.1 h''))⟩

theorem SiteDef.call_exact {s : StructureFreeSite T Γ (.fn ps r)} (hd : d.Ok X0 s) (h0 : X0.Le t) (σ : CodesIn L Γ t) (xs : CodesIn L ps t) :
    (SiteDef.call hd.built h0 σ xs).Keeps fun Y o =>
      ∀ M env, Rels M L t Γ (Ty.up _ s.source.hΓ env) σ.val → ∀ vs, Rels M L t ps vs xs.val →
        (Y.Holds M o.2.1.tm ↔ ((s.fn env).fits L.count).1) ∧
        (Y.Holds M o.2.1.tm → (Y.Holds M o.2.2.tm ↔ (((s.fn env).fits L.count).2 vs (Fittings.dflt ps)).1)) ∧
        (Y.Holds M o.2.1.tm → Y.Holds M o.2.2.tm → Rel M L Y r ((s.fn env).eval vs) o.1.val) :=
  (SiteDef.call_keeps hd.built h0 σ xs).mono fun _ hY h => hd.call_means h0 ((Build.le _).trans hY) hY h

theorem SiteDef.callOpen_exact {s : StructureFreeSite T Γ (.fn ps r)} (hd : d.Ok X0 s) (h0 : X0.Le t) (σ : CodesIn L Γ t) (xs : CodesIn L ps t) :
    (SiteDef.callOpen hd.built h0 σ xs).Keeps fun Y o =>
      ∀ M env, Rels M L t Γ (Ty.up _ s.source.hΓ env) σ.val → ∀ vs, Rels M L t ps vs xs.val →
        (Y.Holds M o.2.1.tm ↔ ((s.fn env).fits L.count).1) ∧
        (Y.Holds M o.2.1.tm → (Y.Holds M o.2.2.tm ↔ (((s.fn env).fits L.count).2 vs (Fittings.dflt ps)).1)) ∧
        (Y.Holds M o.2.1.tm → Y.Holds M o.2.2.tm → Rel M L Y r ((s.fn env).eval vs) o.1.val) :=
  (SiteDef.callOpen_keeps hd.built h0 σ xs).mono fun _ hY h => hd.call_means h0 ((Build.le _).trans hY) hY h

end

/-- The fields of a tuple from position `i` on as codes. -/
def tupleCodes {t : TermTable} {d : Nat} : (Γ : List Ty) → Ty.isStructureFrees T Γ = true → Ty.holdsFns T Γ = false →
    TmIn t (.dt d) → Nat → Build t (CodesIn L Γ)
  | [], _, _, _, _ => .pure .nil
  | a :: Γ, hd, hf, x, i =>
    (G.sel (s := L.sort a) d 0 i x).bind fun h1 y =>
    (tupleCodes Γ (isStructureFrees_cons hd).2 (holdsFns_cons hf).2 (x.lift h1) (i + 1)).bind fun h2 ys =>
    .pure (.cons (.ofTerm (Ty.termCoded_of_isStructureFree (isStructureFrees_cons hd).1 (holdsFns_cons hf).1) (y.lift h2)) ys)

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
    refine ⟨(rel_ofTerm hX).2 ?_,
      hys X hX M (pre ++ [w]) ws zs (by simpa using hxv) (by simp [hl]) hws⟩
    show RelV L a z (X.den M y.id)
    rw [hy X (by le_chain) M, hxv, ← hl, SolverModel.sel_self _ (by simp)]
    simpa using hw

end

end Tazuna.Smt
