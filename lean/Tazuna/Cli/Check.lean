import Tazuna.Cli.Service
import Tazuna.Ir.Load
import Tazuna.Ir.SurfaceThm
import Tazuna.Semantics.Checked
import Tazuna.Semantics.Load
import Tazuna.Semantics.SitesUnique
import Tazuna.Semantics.Equivariance
import Tazuna.Semantics.BehaviorTarget
import Tazuna.Trace.Line

namespace Tazuna.Cli

variable {T : List Ir.TypeDecl}

open Trace (Wire)

def invalidIrLine (e : Ir.Elab.LoadError) : AnyLine :=
  match e.cause with
  | .restricted k _ place => ⟨_, LineOf.restricted k place e.message⟩
  | .converterBug place => ⟨_, LineOf.internalError (LineOf.placedMessage place e.message)⟩
  | .notFunctionBody place p h => findingLine (.notFunctionBody place (p.bodyCall h))
  | .engineLimit => ⟨_, LineOf.internalError e.message⟩

-- A body whose reductions nest two deep, past a fuel of one, ends the load in `Internal.error`, as one nested past
-- `Content.depth` does, and its line names no place.
#guard
  let id : Ir.Content.ContentTerm Empty := .node .lam [.bind 1 (.var 0)]
  let body := .node .call [.node .lam [.bind 1 (.node .call [.var 0, .node (.int 1) []])], id]
  match Ir.Load.reduced 1 "m.f" Empty.elim body, Ir.Load.reduced 2 "m.f" Empty.elim body with
  | .error e, .ok _ => let ⟨k, l⟩ := invalidIrLine e
    (k.line l).1.print == "{\"kind\":\"Internal.error\",\"message\":\"m.f: reducing its body for its sites' digests \
      nests deeper than 1 steps\"}"
  | _, _ => false

def firstDifference (a b : String) : Nat :=
  ((a.toUTF8.toList.zip b.toUTF8.toList).takeWhile fun (x, y) => x == y).length

/-- The IR text as JSON, when it reads and is the text Lean's printer writes for the value it holds (`irWire_print`).
It is read as a trace line is (`Trace.Wire.parse`): an object that names a key twice, which Lean's own parser reads as
its last value, and a number with a fraction or an exponent are refused. The converter writes only Lean's printed text,
so another text, such as one with a space, another key order or another escape, is a converter bug. The IR names
neither a release nor its root module: the launcher runs only an engine of its own version (`--version`), and the
command line names the root. -/
def irWire (text : String) : Except Ir.Elab.LoadError Trace.Wire :=
  match Trace.Wire.parse text with
  | .ok w =>
    if w.print = text then .ok w
    else .error (.bug s!"offset {firstDifference text w.print}: the IR text is not the text Lean prints for its value")
  | .error e => .error (.bug s!"not JSON: {e}")

theorem irWire_print {text : String} {w : Trace.Wire} (h : irWire text = .ok w) : w.print = text := by
  unfold irWire at h
  split at h
  · split at h <;> cases h
    assumption
  · cases h

theorem irWire_readProgram {text : String} {w : Trace.Wire} {p : Ir.Surface.Program}
    (h : irWire text = .ok w) (hp : Ir.Surface.readProgram w = .ok p) : p.toWire.print = text :=
  Ir.Surface.toWire_of_readProgram hp ▸ irWire_print h

theorem reach_canon {P : List (Ir.AnySite T)} {s : Ir.UnresolvedSpec T}
    (h : ∀ v ∈ s.services, v.Reach P) : ∀ v ∈ s.canon.services, v.Reach P := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (Ir.mem_byName.1 hv)
  have h := h w hw
  exact ⟨fun m hm => h.machines m hm, fun x hx => h.reactions x hx, h.apply,
    h.invariants, fun x hx => h.commands x (Ir.ServiceOf.mem_commands_canon.1 hx),
    fun x hx => h.queries x (Ir.ServiceOf.mem_queries_canon.1 hx),
    fun x hx => h.ownCommands x (Ir.ServiceOf.mem_ownCommands_canon.1 hx),
    fun x hx => h.ownQueries x (Ir.ServiceOf.mem_ownQueries_canon.1 hx),
    fun x hx => h.subscriptions x (Ir.mem_byNameThen.1 hx), fun r hr => h.deadlines r (Ir.mem_byName.1 hr)⟩

theorem self_canon {s : Ir.UnresolvedSpec T} (h : ∀ R, ∀ v ∈ s.services, v.Self R) : ∀ R, ∀ v ∈ s.canon.services, v.Self R := by
  intro R v hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (Ir.mem_byName.1 hv)
  have h := h R w hw
  exact ⟨h.initial, h.apply, fun x hx => h.subscriptions x (Ir.mem_byNameThen.1 hx), fun x hx => h.commands x (Ir.ServiceOf.mem_commands_canon.1 hx),
    fun x hx => h.queries x (Ir.ServiceOf.mem_queries_canon.1 hx),
    fun x hx => h.ownCommands x (Ir.ServiceOf.mem_ownCommands_canon.1 hx),
    fun x hx => h.ownQueries x (Ir.ServiceOf.mem_ownQueries_canon.1 hx), fun m hm => h.machines m hm,
    fun x hx => h.reactions x hx, fun x hx => h.deadlines x (Ir.mem_byName.1 hx), h.invariants⟩


open Trace (Wire)
open Tazuna.Ir Tazuna.Smt

/-- A checked service's layout, step environment and gaps at the bounds `b`, built once: check's gaps and every later
question of the service read these. -/
structure ServiceAt (c : CheckedSpec T) {v : ServiceV T} (hv : v ∈ c.spec.services) (b : BoundsV T Nat v.data) where
  L : Layout
  L_eq : L = Layout.ofService (c.layoutKeys v) v b
  lf : LayoutFacts v
  senv : ServiceEnv L c.P v lf
  /-- The encodings of `Encodes` of the service that have no terms, but for some that repeat the gap of one of these
  (`gapsFast_covers`). -/
  gaps : List (GapAt L v lf senv.nT × EncodeGap)
  gaps_eq : gaps = Smt.gapsFast L c.P v senv (L_eq ▸ stateCoded_ofService c.program.defs (c.checked v hv) lf) b.maxSteps

/-- `c.layoutKeys v`, the pending entry's key read from the shapes `lf` holds. -/
def _root_.Tazuna.Ir.CheckedSpec.layoutKeysBy (c : CheckedSpec T) {v : ServiceV T} (lf : LayoutFacts v) : Array DeclKey :=
  c.keys.push (TypeText.keyOf c.keys (pendingDeclOf v.name lf.shapes))

theorem _root_.Tazuna.Ir.CheckedSpec.layoutKeysBy_eq (c : CheckedSpec T) {v : ServiceV T} (lf : LayoutFacts v) :
    c.layoutKeysBy lf = c.layoutKeys v := by
  rw [CheckedSpec.layoutKeysBy, CheckedSpec.layoutKeys, pendingDecl, lf.shapes_eq]

/-- The service's layout `L` and its gaps at the bounds `b`, its table read from `lf`. -/
def ServiceAt.ofLayout (c : CheckedSpec T) {v : ServiceV T} (hv : v ∈ c.spec.services) (b : BoundsV T Nat v.data)
    (lf : LayoutFacts v) (L : Layout) (hL : L = Layout.ofService (c.layoutKeys v) v b) : ServiceAt c hv b :=
  let senv := serviceEnvOf (L := L) (hL ▸ serviceEnv_ofService (bnd := b) (lf := lf) hv)
  ⟨L, hL, lf, senv, Smt.gapsFast L c.P v senv (hL ▸ stateCoded_ofService c.program.defs (c.checked v hv) lf) b.maxSteps, rfl⟩

/-- The service's layout and gaps at the bounds `b`, its kinds read from `U`, the tables of definitions that extend its
functions' (`hU`). -/
def ServiceAt.of (c : CheckedSpec T) {v : ServiceV T} (hv : v ∈ c.spec.services) (b : BoundsV T Nat v.data) {G : List Ty}
    {D : Defs T G} (U : DefsUses D) (hU : ∀ r ∈ rootFuns v, r.2.source.defs.IsPrefix D) : ServiceAt c hv b :=
  let lf := LayoutFacts.ofService hv
  ServiceAt.ofLayout c hv b lf (Layout.ofServiceBy (U.kindsOfBy lf (c.layoutKeysBy lf) hU) lf b) (by
    rw [Layout.ofServiceBy_eq, DefsUses.kindsOfBy_eq, CheckedSpec.layoutKeysBy_eq]; exact U.ofService_eq _ v hU b)

section
variable {c : CheckedSpec T} {v : ServiceV T} {hv : v ∈ c.spec.services} {b : BoundsV T Nat v.data}

theorem ServiceAt.coded (s : ServiceAt c hv b) : StateCoded s.L v :=
  s.L_eq ▸ stateCoded_ofService c.program.defs (c.checked v hv) s.lf

/-- The encodings of `Encodes` of the service that have no terms. -/
abbrev ServiceAt.allGaps (s : ServiceAt c hv b) : List (GapAt s.L v s.lf s.senv.nT × EncodeGap) :=
  Smt.gaps s.L c.P v s.senv s.coded b.maxSteps

theorem ServiceAt.gaps_covers (s : ServiceAt c hv b) :
    ∃ rest, s.allGaps = s.gaps ++ rest ∧ ∀ x ∈ rest, ∃ y ∈ s.gaps, y.2 = x.2 := by
  rw [s.gaps_eq]
  exact gapsFast_covers

end

/-- The line check prints for an encoding of the service `v` with no terms: the construct the spec subset leaves out,
named in `message`, at the place of the construct the encoding meets it in (`pl`; the service's where it meets it in a
step's own types, not in the spec's code), or the rule of the model's bounds (at `bounds`, the scope's) or of the
spec's structure that the spec breaks. -/
def _root_.Tazuna.Smt.Unencodable.line (v : ServiceV T) (model : String) (bounds : SpecPlace) (pl : Option SpecPlace)
    (message : String) : Unencodable → AnyLine
  | .function _ => ⟨_, LineOf.restricted .functionChoice at_ message⟩
  | .equality _ => ⟨_, LineOf.restricted .incomparable at_ message⟩
  | .builtin _ | .requestClosure | .unsortable _ =>
    ⟨_, LineOf.restricted .structureValue at_ message⟩
  | .slots _ => ⟨_, LineOf.initialBounds bounds model v.name⟩
where
  /-- The construct's place, or the service's for a gap in a step's own types. -/
  at_ : SpecPlace := match pl with
    | some p => p
    | none => v.place

/-- Where a gap is, as a line names it: the input kind's step, the deadline at it, or search's run from the initial
state. -/
def gapPlace {v : ServiceV T} {L : Layout} {lf : LayoutFacts v} {n : Nat} : GapAt L v lf n → String
  | .step inp | .run (some inp) => inp.text (responseStep lf.shapes)
  | .deadline r inp => s!"deadline {r} at {inp.text (responseStep lf.shapes)}"
  | .run none => "the initial state"

theorem ServiceAt.allGaps_reported {c : CheckedSpec T} {v : ServiceV T} {hv : v ∈ c.spec.services} {b : BoundsV T Nat v.data}
    (s : ServiceAt c hv b) : ∀ p ∈ s.allGaps, p.2.isLayout = false ∧ p.2.within (T.length + 1) = true := by
  obtain ⟨L, hL, lf, senv, -, -⟩ := s
  subst hL
  intro p hp
  simp only [ServiceAt.allGaps, Smt.gaps, List.mem_append, List.mem_flatMap] at hp
  rcases hp with ⟨inp, hinp, hk⟩ | hr
  · unfold kindGaps kindGapsWith at hk
    split at hk
    · rename_i r hr
      rw [List.mem_singleton] at hk; subst hk
      exact sound_error (stepAsk_ofService hv _ inp hinp) hr
    · split at hk
      · obtain ⟨deadline, hdeadline, hq⟩ := List.mem_filterMap.1 hk
        split at hq
        · rename_i r hr; cases hq; exact sound_error (deadlineQuestions_ofService c hv hdeadline _ inp _) hr
        · cases hq
      · cases hk
  · unfold runGaps at hr
    split at hr
    · rename_i r he; rw [List.mem_singleton] at hr; subst hr; exact sound_error (unrollBase_ofService hv _ _) he
    · rename_i B he
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
      have h := unrollBase_ofService hv senv (List.replicate b.maxSteps none)
      rw [he] at h
      exact h q hq

theorem EncodeGap.reported_within {tb : Nat} {r : EncodeGap} (h : r.isLayout = false ∧ r.within tb = true) :
    (r.reported h.1).within tb = true := by
  cases r with
  | unencodable l _ => exact h.2
  | layout _ => simp [EncodeGap.isLayout] at h

theorem ServiceAt.declared_within {c : CheckedSpec T} {v : ServiceV T} {hv : v ∈ c.spec.services} {b : BoundsV T Nat v.data}
    (s : ServiceAt c hv b) (hb : ∀ x ∈ b.except, x.of.Reach c.P) : ∀ j ∈ s.L.declared, j < T.length + 1 := by
  rw [s.L_eq]
  intro j hj
  obtain ⟨⟨t, n⟩, ht, hj⟩ := List.mem_filterMap.1 hj
  have hw := layout_within hv hb _ ht
  cases t <;> simp only [Option.some.injEq, reduceCtorEq] at hj
  subst hj
  exact (Ty.within_adt.1 hw).1

/-- A service of the spec with its layout and environment at its scope's bounds. -/
abbrev BuiltService (c : CheckedSpec T) (bounds : ∀ v ∈ c.spec.services, BoundsV T Nat v.data) : Type :=
  (x : {v // v ∈ c.spec.services}) × ServiceAt c x.2 (bounds x.1 x.2)

theorem ServiceAt.gaps_reported {c : CheckedSpec T} {v : ServiceV T} {hv : v ∈ c.spec.services} {b : BoundsV T Nat v.data}
    (s : ServiceAt c hv b) : ∀ p ∈ s.gaps, p.2.isLayout = false ∧ p.2.within (T.length + 1) = true := by
  intro p hp
  obtain ⟨rest, he, -⟩ := s.gaps_covers
  exact s.allGaps_reported p (he ▸ List.mem_append_left rest hp)

/-- check's line for each gap of `gs`, gaps of the service `s`, with the gap's text and construct. -/
def gapLinesOf (c : CheckedSpec T) (model : String) {v : ServiceV T} {hv : v ∈ c.spec.services} {b : BoundsV T Nat v.data}
    (s : ServiceAt c hv b) (boundsAt : SpecPlace) (hb : ∀ x ∈ b.except, x.of.Reach c.P)
    (gs : List (GapAt s.L v s.lf s.senv.nT × EncodeGap))
    (hgs : ∀ p ∈ gs, p.2.isLayout = false ∧ p.2.within (T.length + 1) = true) : List (AnyLine × String × Option SpecPlace) :=
  gs.pmap (fun (at_, r) hr =>
    let l := r.reported hr.1
    let gap := (l.text (typeName (c.layoutKeysBy s.lf) s.L.declared)).get
      (Unencodable.text_isSome (fun _ hi => typeName_isSome
        (by rw [c.layoutKeysBy_eq, c.layoutKeys_size]; exact s.declared_within hb)
        (by rw [c.layoutKeysBy_eq, c.layoutKeys_size]; exact hi)) (EncodeGap.reported_within hr))
    (l.line v model boundsAt r.place? s!"model {model}(): {v.name}: {gapPlace at_}: {gap}", (gap, r.place?))) hgs

/-- Two lines of one kind with one text and construct: check prints the first. -/
def sameLine (a b : AnyLine × String × Option SpecPlace) : Bool := a.1.1.name == b.1.1.name && a.2 == b.2

/-- check's lines for the gaps of each service at its scope's bounds, one per kind, text and construct, at the first
step that has it. -/
def gapLines (c : CheckedSpec T) (model : String) {bounds : ∀ v ∈ c.spec.services, BoundsV T Nat v.data}
    (built : List (BuiltService c bounds)) (boundsAt : ∀ v ∈ c.spec.services, SpecPlace)
    (hb : ∀ v (hv : v ∈ c.spec.services), ∀ x ∈ (bounds v hv).except, x.of.Reach c.P) : List AnyLine :=
  ((built.flatMap fun ⟨⟨v, hv⟩, s⟩ => gapLinesOf c model s (boundsAt v hv) (hb v hv) s.gaps s.gaps_reported).eraseDupsBy
    sameLine).map (·.1)

theorem Unencodable.line_fst (v : ServiceV T) (model : String) (bounds : SpecPlace) (pl : Option SpecPlace)
    (m m' : String) (l : Unencodable) : (l.line v model bounds pl m).1 = (l.line v model bounds pl m').1 := by
  cases l <;> rfl

/-- What `List.eraseDupsBy` keeps of the elements before, from its kept elements `bs`. -/
private def keptAfter {α : Type} (r : α → α → Bool) (l : List α) (bs : List α) : List α :=
  l.foldl (fun bs a => if bs.any (r a) then bs else a :: bs) bs

private theorem loop_append {α : Type} (r : α → α → Bool) :
    (l X bs : List α) → List.eraseDupsBy.loop r (l ++ X) bs = List.eraseDupsBy.loop r X (keptAfter r l bs)
  | [], _, _ => rfl
  | a :: l, X, bs => by
    simp only [List.cons_append, List.eraseDupsBy.loop, keptAfter, List.foldl_cons]
    split <;> rename_i h <;> simp only [h, ite_true, ite_false, Bool.false_eq_true] <;> exact loop_append r l X _

private theorem keptAfter_mono {α : Type} (r : α → α → Bool) :
    (l bs : List α) → ∀ x ∈ bs, x ∈ keptAfter r l bs
  | [], _, _, h => h
  | a :: l, bs, x, h => by
    simp only [keptAfter, List.foldl_cons]
    refine keptAfter_mono r l _ x ?_
    split
    · exact h
    · exact List.mem_cons_of_mem _ h

private theorem keptAfter_covers {α : Type} (r : α → α → Bool) (hrefl : ∀ a, r a a = true) :
    (l bs : List α) → ∀ y ∈ l, ∃ b ∈ keptAfter r l bs, r y b = true
  | [], _, _, h => nomatch h
  | a :: l, bs, y, h => by
    simp only [keptAfter, List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · split
      · rename_i ha
        obtain ⟨b, hb, hr⟩ := List.any_eq_true.1 ha
        exact ⟨b, keptAfter_mono r l _ b hb, hr⟩
      · exact ⟨y, keptAfter_mono r l _ y List.mem_cons_self, hrefl y⟩
    · exact keptAfter_covers r hrefl l _ y h

private theorem keptAfter_dups {α : Type} (r : α → α → Bool) (htrans : ∀ a b c, r a b = true → r b c = true → r a c = true)
    (hsymm : ∀ a b, r a b = true → r b a = true) :
    (rest bs : List α) → (∀ x ∈ rest, ∃ b ∈ bs, r b x = true) → keptAfter r rest bs = bs
  | [], _, _ => rfl
  | x :: rest, bs, h => by
    obtain ⟨b, hb, hr⟩ := h x List.mem_cons_self
    have hx : bs.any (r x) = true := List.any_eq_true.2 ⟨b, hb, hsymm _ _ hr⟩
    simp only [keptAfter, List.foldl_cons, hx, ite_true]
    exact keptAfter_dups r htrans hsymm rest bs fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- `List.eraseDupsBy` drops elements that each are, by the equivalence `r`, an element of the same block before. -/
theorem eraseDupsBy_flatMap_dups {α β : Type} (r : β → β → Bool) (hrefl : ∀ a, r a a = true)
    (hsymm : ∀ a b, r a b = true → r b a = true) (htrans : ∀ a b c, r a b = true → r b c = true → r a c = true)
    (f g : α → List β) (h : ∀ a, ∃ rest, g a = f a ++ rest ∧ ∀ x ∈ rest, ∃ y ∈ f a, r y x = true) (as : List α) :
    (as.flatMap g).eraseDupsBy r = (as.flatMap f).eraseDupsBy r := by
  suffices ∀ (as : List α) bs, List.eraseDupsBy.loop r (as.flatMap g) bs = List.eraseDupsBy.loop r (as.flatMap f) bs from
    this as []
  intro as
  induction as with
  | nil => intro _; rfl
  | cons a as ih =>
    intro bs
    obtain ⟨rest, he, hr⟩ := h a
    simp only [List.flatMap_cons, he, List.append_assoc, loop_append]
    rw [keptAfter_dups r htrans hsymm rest _ fun x hx => ?_]
    · exact ih _
    · obtain ⟨y, hy, hyx⟩ := hr x hx
      obtain ⟨b, hb, hyb⟩ := keptAfter_covers r hrefl (f a) bs y hy
      exact ⟨b, hb, htrans _ _ _ (hsymm _ _ hyb) hyx⟩

/-- check prints the lines of every encoding of `Encodes` that has no terms: the gaps `ServiceAt.gaps` leaves out each
have the line of a gap before them. -/
theorem gapLines_allGaps (c : CheckedSpec T) (model : String) {bounds : ∀ v ∈ c.spec.services, BoundsV T Nat v.data}
    (built : List (BuiltService c bounds)) (boundsAt : ∀ v ∈ c.spec.services, SpecPlace)
    (hb : ∀ v (hv : v ∈ c.spec.services), ∀ x ∈ (bounds v hv).except, x.of.Reach c.P) :
    gapLines c model built boundsAt hb = ((built.flatMap fun ⟨⟨v, hv⟩, s⟩ =>
      gapLinesOf c model s (boundsAt v hv) (hb v hv) s.allGaps s.allGaps_reported).eraseDupsBy sameLine).map (·.1) := by
  have hrefl : ∀ a, sameLine a a = true := fun _ => by simp [sameLine]
  have hsymm : ∀ a b, sameLine a b = true → sameLine b a = true := fun _ _ h => by
    simp only [sameLine, Bool.and_eq_true, beq_iff_eq] at h ⊢; exact ⟨h.1.symm, h.2.symm⟩
  have htrans : ∀ a b d, sameLine a b = true → sameLine b d = true → sameLine a d = true := fun _ _ _ h h' => by
    simp only [sameLine, Bool.and_eq_true, beq_iff_eq] at h h' ⊢; exact ⟨h.1.trans h'.1, h.2.trans h'.2⟩
  unfold gapLines
  refine congrArg (List.map (·.1)) (eraseDupsBy_flatMap_dups sameLine hrefl hsymm htrans _ _ (fun x => ?_) built).symm
  obtain ⟨⟨v, hv⟩, s⟩ := x
  obtain ⟨rest, he, hr⟩ := s.gaps_covers
  have hrest : ∀ p ∈ rest, p.2.isLayout = false ∧ p.2.within (T.length + 1) = true :=
    fun p hp => s.allGaps_reported p (he ▸ List.mem_append_right _ hp)
  refine ⟨gapLinesOf c model s (boundsAt v hv) (hb v hv) rest hrest, ?_, fun x hx => ?_⟩
  · have key : ∀ (l : List (GapAt s.L v s.lf s.senv.nT × EncodeGap))
        (hl : ∀ p ∈ l, p.2.isLayout = false ∧ p.2.within (T.length + 1) = true), l = s.gaps ++ rest →
        gapLinesOf c model s (boundsAt v hv) (hb v hv) l hl =
          gapLinesOf c model s (boundsAt v hv) (hb v hv) s.gaps s.gaps_reported ++
            gapLinesOf c model s (boundsAt v hv) (hb v hv) rest hrest := by
      rintro l hl rfl
      exact List.pmap_append ..
    exact key _ _ he
  · obtain ⟨p, hp, rfl⟩ := List.mem_pmap.1 hx
    obtain ⟨q, hq, hqp⟩ := hr p hp
    refine ⟨_, List.mem_pmap.2 ⟨q, hq, rfl⟩, ?_⟩
    obtain ⟨at_q, rq⟩ := q
    obtain ⟨at_p, rp⟩ := p
    cases hqp
    simp only [sameLine, Bool.and_eq_true, beq_iff_eq]
    exact ⟨congrArg Kind.name (Unencodable.line_fst ..), trivial⟩

theorem boundsAt_reach {P : List (AnySite T)} {sc : ScopeV T Int} {d : Ty} (hd : sc.toNat.data = d)
    (h : ∀ x ∈ sc.except, x.of.Reach P) : ∀ x ∈ (sc.toNat.boundsAt hd).except, x.of.Reach P := by
  obtain ⟨_, data, _, except, _, _, _, _, _, _, _, _, _, _⟩ := sc
  subst hd
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact h y hy

/-- The labels of the `fresh` calls a command or an own command reaches from its `decide` and `ensures`, each call
once. -/
def freshLabelsOf {d e : Ir.Ty} {side : Ir.Side} (x : Ir.CommandEntry T d e side) : List (String × SpecPlace) :=
  ((x.decide.any :: Ir.RuleV.anys x.ensures).flatMap fun f =>
    (f.2.uses fun D e => e.primUses D.consts (· == .fresh)).filterMap fun
      | .call _ [_, .lit (.str s)] pl => some (s.1, pl)
      | _ => none).eraseDups

/-- A command or an own command that reaches two `fresh` calls of one label: a label is one id of the command's run,
so one call writes it. Two commands may each write the label. -/
def freshLabelRules (s : Ir.UnresolvedSpec T) : List Ir.Finding :=
  let dups {side : Ir.Side} {d e : Ir.Ty} (x : Ir.CommandEntry T d e side) : List Ir.Finding :=
    (Ir.laterDups (·.1) (freshLabelsOf x)).map fun (n, pl) => .duplicateName pl .command n
  (s.services.flatMap fun v => v.commands.flatMap dups ++ v.ownCommands.flatMap dups).eraseDups

abbrev Refusal := List AnyLine

/-- check of the spec `s` that `p` evaluates to, with a model function's findings `modelFindings`: the spec it resolves
(`UnresolvedSpec.resolve`) when neither has a finding. `U` holds the tables of definitions that extend those of each
function of the spec (`hU`). -/
private def checkedOf {r : Ir.Ty} (hT : Ir.TableOk T) (p : Ir.Program T r) (s : Ir.UnresolvedSpec T) {G : List Ir.Ty} {D : Ir.Defs T G}
    (U : Ir.DefsUses D) (hU : ∀ v ∈ s.services, ∀ f ∈ Ir.rootFuns v, f.2.source.defs.IsPrefix D)
    (modelFindings : List Ir.ModelFinding) (model : String) (hreach : ∀ v ∈ s.services, v.Reach p.defs.sites)
    (hself : ∀ R, ∀ v ∈ s.services, v.Self R)
    (hsQ : s.TysWithin (Ty.Ok T true)) :
    Except Refusal { c : Ir.CheckedSpec T // (∃ h, c.spec = s.resolve h) ∧ c.P = p.defs.sites ∧ modelFindings = [] } :=
  have hP : Ir.SitesUnique p.defs.sites := p.sitesUnique
  have hsw : s.TysWithin (·.within T.length = true) := hsQ.mono fun _ h => h.1
  let nameFindings := s.services.flatMap (·.ruleNameRules) ++ Ir.caseNameRules p.declared ++
    Ir.nameCharacterRules (s.givenNames ++ p.defs.freshLabels) ++
    (p.defs.outsideNameRules ++ p.defs.freshNameRules) ++ freshLabelRules s
  match h : Ir.UnresolvedSpec.illegal s (p.defs.collect handlesAtC) p.defs.sites (fun v hv => U.sentHandles v (hU v hv)),
      nameFindings, hm : modelFindings with
  | [], [], [] =>
    .ok ⟨⟨r, p, Ir.UnresolvedSpec.resolveChecked h, Ir.check_ok hT hP hreach hsQ (fun x hx => ⟨(p.sitesOk x hx).2.2.2 rfl, (p.sitesOk x hx).2.2.1⟩)
      (fun v hv => U.sentHandles_eq v (hU v hv)) h,
      fun x hx => by
        have hx : x ∈ (p.defs.collect handlesAtC).map (·.2) := by rw [Defs.handlesAt_snd]; exact hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact Ir.handles_ok h y hy,
      fun R v hv => by
        obtain ⟨u, hu, rfl⟩ := Ir.UnresolvedSpec.mem_resolve hv
        exact Ir.UnresolvedService.self_resolve (hself R u hu),
      fun v hv => by
        obtain ⟨u, hu, rfl⟩ := Ir.UnresolvedSpec.mem_resolve hv
        exact Ir.UnresolvedService.tysWithin_resolve (hsw.services u hu)⟩, ⟨_, rfl⟩, rfl, rfl⟩
  | findings, names, models =>
    .error ((findings ++ names).map findingLine ++ models.map (modelFindingLine model))

/-- The spec of the root module, elaborated once: check of the spec and of each model function read it. -/
def specLoadOf (j : Trace.Wire) (root : String) : Except Refusal Ir.Load.SpecLoad :=
  match Ir.Load.noSpec j root, Ir.Load.loadSpec j root with
  | .error e, _ => .error [invalidIrLine e]
  | .ok (some message), _ => .error [⟨_, LineOf.usageArguments message⟩]
  | .ok none, .error es => .error (es.map invalidIrLine)
  | .ok none, .ok s => .ok s

/-- Each function of the spec of `s` has definitions that the spec program's extend. -/
theorem _root_.Tazuna.Ir.Load.SpecLoad.rootFuns_prefix (s : Ir.Load.SpecLoad) :
    ∀ v ∈ (s.program.eval ()).canon.services, ∀ f ∈ Ir.rootFuns v, f.2.source.defs.IsPrefix s.program.defs :=
  fun v hv f hf => Ir.Defs.within_of_sites _ _ (Ir.rootFuns_reach (reach_canon (Ir.Reach_dsl.1 (Ir.Reach_fn.1 (Ir.Program.reach s.program) () trivial)) v hv) f hf)

private def specOf (s : Ir.Load.SpecLoad) (U : Ir.DefsUses s.program.defs) : Except Refusal (Ir.CheckedSpec s.pr.T) :=
  let p := s.program
  have hreach : ∀ v ∈ (p.eval ()).services, v.Reach p.defs.sites := Ir.Reach_dsl.1 (Ir.Reach_fn.1 (Ir.Program.reach p) () trivial)
  (checkedOf s.pr.table p (p.eval ()).canon U s.rootFuns_prefix [] "" (reach_canon hreach)
    (self_canon fun R => Ir.Ty.relWith_dsl.1 (Ir.Ty.relWith_fn.1 (Ir.Defs.get_rel (R := R) p.defs p.root) () () trivial) rfl)
    (Ir.UnresolvedSpec.tysWithin_canon (Ir.TysIn_dsl.1 (Ir.TysIn_fn.1 (Ir.Program.tysIn p p.argsOk) () trivial)))).map (·.1)

structure ModelParts (T : List Ir.TypeDecl) where
  checked : Ir.CheckedSpec T
  model : Ir.ModelV T Nat
  /-- Each service's one scope, of its data type. -/
  scope : ∀ v ∈ checked.spec.services, { sc : Ir.ScopeV T Nat // sc.data = v.data }
  /-- The solver's limit is positive: check found the model's `resource_limit` at least its floor, 1. -/
  resourceLimitPos : 0 < model.resourceLimit
  /-- Each service of the spec at its scope's bounds, in the spec's order, as check built it. -/
  services : List (CheckedService checked)

/-- check of the model function `name` of the spec load `s`, with `U`, the tables of the spec program's definitions:
the model's program evaluates to the spec of `s` (`SpecLoad.model_spec`), so the spec's functions are the ones the
tables cover. -/
def checkModel (s : Ir.Load.SpecLoad) (U : Ir.DefsUses s.program.defs) (name : String) : Except Refusal (ModelParts s.pr.T) := do
  match hp : s.model name with
  | .error es => throw (es.map invalidIrLine)
  | .ok p =>
    let m : Ir.ModelV s.pr.T Int := (p.eval ()).2.1
    have hs : Ir.Reach p.defs.sites Ir.Ty.spec (p.eval ()).1 := (Ir.Reach_tuple.1 (Ir.Reach_fn.1 (Ir.Program.reach p) () trivial)).1
    have hU : ∀ v ∈ (p.eval ()).1.canon.services, ∀ f ∈ Ir.rootFuns v, f.2.source.defs.IsPrefix s.program.defs := by
      rw [Ir.Load.SpecLoad.model_spec hp]; exact s.rootFuns_prefix
    let spec := (p.eval ()).1.canon
    let ⟨c, hc, hP, hm⟩ ← checkedOf s.pr.table p spec U hU (m.illegal spec) name (reach_canon (Ir.Reach_dsl.1 hs))
      (self_canon fun R => Ir.Ty.relWith_dsl.1 (Ir.Ty.relWith_tuple.1 (Ir.Ty.relWith_fn.1 (Ir.Defs.get_rel (R := R) p.defs p.root) () () trivial)).1 rfl)
      (Ir.UnresolvedSpec.tysWithin_canon (Ir.TysIn_dsl.1 (Ir.TysIn_tuple.1 (Ir.TysIn_fn.1 (Ir.Program.tysIn p p.argsOk) () trivial)).1))
    let found : ∀ v ∈ c.spec.services, { sc // m.scopeFor v.name v.data = .ok sc } := fun v hv =>
      match hs : m.scopeFor v.name v.data with
      | .ok sc => ⟨sc, rfl⟩
      | .error _ => False.elim (by
        obtain ⟨_, he⟩ := hc
        obtain ⟨u, hu, rfl⟩ := Ir.UnresolvedSpec.mem_resolve (he ▸ hv)
        exact Ir.ModelV.scopeFor_ok hm hu hs)
    have hUc : ∀ v ∈ c.spec.services, ∀ f ∈ Ir.rootFuns v, f.2.source.defs.IsPrefix s.program.defs := fun v hv f hf => by
      obtain ⟨_, he⟩ := hc
      obtain ⟨u, hu, rfl⟩ := Ir.UnresolvedSpec.mem_resolve (he ▸ hv)
      exact hU u hu f (Ir.UnresolvedService.rootFuns_resolve ▸ hf)
    let scope : ∀ v ∈ c.spec.services, { sc : ScopeV s.pr.T Nat // sc.data = v.data } := fun v hv =>
      ⟨(found v hv).1.1.toNat, (found v hv).1.2⟩
    let bounds : ∀ v ∈ c.spec.services, BoundsV s.pr.T Nat v.data := fun v hv => (scope v hv).1.boundsAt (scope v hv).2
    let built : List (BuiltService c bounds) :=
      c.spec.services.attach.map fun ⟨v, hv⟩ => ⟨⟨v, hv⟩, ServiceAt.of c hv (bounds v hv) U (hUc v hv)⟩
    if hg : built.all (·.2.gaps.isEmpty) = true then
      if hi : built.all (fun x => initFitsIn x.2.L x.1.1 x.2.lf.table x.2.lf.table_eq) = true then
        let missing := c.spec.services.attach.flatMap fun ⟨v, hv⟩ =>
          (Explore.untried (triesOf c (scope v hv).1 v) v).map fun (k, fs) =>
            (⟨_, LineOf.valuesMissing (scope v hv).1.explorePlace name v.name k
              (fs.map fun (path, l) => (path, l.name))⟩ : AnyLine)
        unless missing.isEmpty do throw missing
        return ⟨c, m.toNat, scope, Ir.ModelV.resourceLimit_pos (Ir.ModelV.floors_of_illegal hm),
          built.attach.zipIdx.map fun (⟨⟨⟨v, hv⟩, s⟩, hx⟩, place) =>
            ⟨v, place, hv, bounds v hv, s.L, s.L_eq, s.lf, s.senv,
              encodes_of_gaps _ _ _ _ _ _ (gapsFast_nil (s.gaps_eq ▸ by simpa using List.all_eq_true.1 hg _ hx)),
              initFitsIn_eq _ _ s.lf.table_eq ▸ List.all_eq_true.1 hi _ hx, inputsFitIn s.L v s.lf,
              inputsFitIn_eq s.L v s.lf⟩⟩
      else
        throw (built.filterMap fun ⟨⟨v, hv⟩, s⟩ =>
          if initFitsIn s.L v s.lf.table s.lf.table_eq then none
          else some ⟨_, LineOf.initialBounds (scope v hv).1.boundsPlace name v.name⟩)
    else
      have hmr : ∀ sc ∈ m.scopes, ∀ x ∈ sc.except, x.of.Reach c.P :=
        hP ▸ Ir.Reach_dsl.1 (Ir.Reach_tuple.1 (Ir.Reach_fn.1 (Ir.Program.reach p) () trivial)).2.1
      throw (gapLines c name built (fun v hv => (scope v hv).1.boundsPlace) fun v hv => boundsAt_reach (scope v hv).2
        (hmr _ (Ir.ModelV.scopeFor_mem (found v hv).2)))

structure CheckedModel (T : List Ir.TypeDecl) extends ModelParts T where
  /-- Only check builds one: its parts are what check makes of a model function of some IR, whose table is `T`. -/
  checkBuilt : ∃ j root name, ∃ s : Ir.Load.SpecLoad, ∃ hT : s.pr.T = T, specLoadOf j root = .ok s ∧
    checkModel s (Ir.DefsUses.of s.program.defs) name = .ok (hT ▸ toModelParts)

/-- check of the IR text `text` of the root module `root`: the IR as JSON (`irWire`), the spec's type table, the spec,
and each model function of the root module by name, or the lines that refuse them. -/
def checkRoot (root text : String) :
    Except Refusal (Trace.Wire × (T : List Ir.TypeDecl) × Ir.CheckedSpec T × List (String × CheckedModel T)) := do
  let j ← (irWire text).mapError fun e => [invalidIrLine e]
  match hs : specLoadOf j root with
  | .error lines => throw lines
  | .ok s =>
  let U := Ir.DefsUses.of s.program.defs
  let c ← specOf s U
  let names ← (Ir.Load.models j root).mapError fun e => [invalidIrLine e]
  let tried : List (Except Refusal (String × CheckedModel s.pr.T)) := names.map fun name =>
    match h : checkModel s U name with
    | .ok parts => .ok (name, ⟨parts, j, root, name, s, rfl, hs, h⟩)
    | .error lines => .error lines
  let models := tried.filterMap (·.toOption)
  if models.length = names.length then return (j, ⟨s.pr.T, c, models⟩)
  else throw (tried.flatMap fun | .error lines => lines | .ok _ => [])

/-- A spec check passed: the root module, the IR it read, the spec's type table, the spec, and each model function of
the root module by name. Every subcommand runs on one (`CheckedRoot.run`). -/
structure CheckedRoot where
  root : String
  ir : Trace.Wire
  T : List Ir.TypeDecl
  checked : Ir.CheckedSpec T
  models : List (String × CheckedModel T)
  /-- Only check builds one: its IR, table, spec and models are what check makes of some IR text. -/
  checkBuilt : ∃ text, checkRoot root text = .ok (ir, ⟨T, checked, models⟩)

/-- Runs a subcommand on the spec at `path` once check passes it: the one way a subcommand gets a spec. -/
def CheckedRoot.run (root path : String) (command : CheckedRoot → CliM Unit) : CliM Unit := do
  let text ← IO.FS.readFile path
  match h : checkRoot root text with
  | .ok (j, ⟨T, c, models⟩) => command ⟨root, j, T, c, models, text, h⟩
  | .error lines => lines.forM fun ⟨_, l⟩ => emit l

def CheckedRoot.model (c : CheckedRoot) (name : String) : CliM (Option (CheckedModel c.T)) := do
  match c.models.lookup name with
  | some cm => return some cm
  | none =>
    let models := match c.models with
      | [] => "it defines none"
      | ms => "its models: " ++ ", ".intercalate (ms.map Prod.fst)
    emit (LineOf.usageArguments s!"{c.root} defines no model function {name}() -> tazuna.Model; {models}")
    return none

def check (c : CheckedRoot) : CliM Unit :=
  c.checked.spec.services.forM fun v => emit (LineOf.checkPassed v.name)

end Tazuna.Cli
