import Tazuna.Smt.RuleCode
import Tazuna.Smt.Encode.Eq

/-! A handler's call on terms of a table, and what it claims, stated once, over structure-free values, for the
builders that call a service's functions. -/

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir TermTable

section
variable {L : Layout T} {ps : List Ty} {r : Ty}

/-- A handler's arguments as codes. -/
def HandlerDef.codes (d : HandlerDef L ps r) {t : TermTable} (xs : ItemsIn t (ps.map L.sort)) : CodesIn L ps t := .ofItems ps d.hps xs

/-- The handler `d`, defined in `X0`, called on `xs`: its result and its application's fitting condition. -/
def HandlerDef.callIn {f : Closure T (.fn ps r)} {d : HandlerDef L ps r} {X0 : TermTable} (hd : d.Ok X0 f)
    {t : TermTable} (h0 : X0.Le t) (xs : ItemsIn t (ps.map L.sort)) :
    Build t fun u => TmIn u (L.sort r) × TmIn u .bool :=
  (HandlerDef.call hd.built h0 (d.codes xs)).bind fun _ o => .pure (CodeIn.term d.hr o.1, o.2)

/-- `callIn` with its result opened, as `HandlerDef.callOpen`. -/
def HandlerDef.callOpenIn {f : Closure T (.fn ps r)} {d : HandlerDef L ps r} {X0 : TermTable} (hd : d.Ok X0 f)
    {t : TermTable} (h0 : X0.Le t) (xs : ItemsIn t (ps.map L.sort)) :
    Build t fun u => TmIn u (L.sort r) × TmIn u .bool :=
  (HandlerDef.callOpen hd.built h0 (d.codes xs)).bind fun _ o => .pure (CodeIn.term d.hr o.1, o.2)

/-- What a call of `f`'s definition on `xs` claims at `X`: where `f`'s closure fits, the condition is exact for its
application's fitting at the values `xs` stand for and, where it holds, the result is `f`'s there. -/
def CallClaim (f : Fun T (.fn ps r)) (hr : r.isStructureFree T = true) (X0 : TermTable) (d : HandlerDef L ps r)
    {t : TermTable} (xs : ItemsIn t (ps.map L.sort)) (X : TermTable) {u : TermTable}
    (o : TmIn u (L.sort r) × TmIn u .bool) : Prop :=
  ∀ M, X0.Holds M d.fits → ∀ args : (Ty.tuple ps).den0 T, RelStructureFrees L ps args (xs.val.dens X M) →
    (X.Holds M o.2.tm ↔ f.appFits L.count args) ∧
    (X.Holds M o.2.tm → RelV (T := T) L r (Ty.up r hr (f.fn args)) (X.den M o.1.id))

variable {f : Fun T (.fn ps r)} {d : HandlerDef L ps r} {X0 : TermTable}

/-- What a call of the closure `f`'s definition claims at `X`, over structure-free arguments. -/
theorem HandlerDef.term_eval {f : Closure T (.fn ps r)} (hps : (Ty.tuple ps).isStructureFree T = true)
    {t u X : TermTable} (htX : t.Le X) (huX : u.Le X) (xs : ItemsIn t (ps.map L.sort)) {o : CodeIn L r u × TmIn u .bool}
    (ho : ∀ M, X0.Holds M d.fits → ∀ vs, Rels M L t ps vs (d.codes xs).val →
      (X.Holds M o.2.tm ↔ ((f.fits L.count).2 vs (Fittings.dflt ps)).1) ∧
        (X.Holds M o.2.tm → Rel M L X r (f.eval vs) o.1.val))
    {M : SolverModel} (hf : X0.Holds M d.fits) (args : (Ty.tuple ps).den0 T)
    (hargs : RelStructureFrees L ps args (xs.val.dens X M)) :
    (X.Holds M o.2.tm ↔ ((f.fits L.count).2 (Ty.up (.tuple ps) hps args) (Fittings.dflt ps)).1) ∧
    (X.Holds M o.2.tm →
      RelV (T := T) L r (f.eval (Ty.up (.tuple ps) hps args)) (X.den M (CodeIn.term d.hr o.1).id)) := by
  rw [SlotItems.dens_le htX M xs.valid] at hargs
  obtain ⟨e1, e2⟩ := ho M hf _ (rels_ofItems (.refl _) (relStructureFrees_up ps hps args _ hargs))
  exact ⟨e1, fun hc => (rel_term d.hr _ huX).1 (e2 hc)⟩

theorem HandlerDef.term_means (hr : r.isStructureFree T = true) {t u X : TermTable} (htX : t.Le X) (huX : u.Le X)
    (xs : ItemsIn t (ps.map L.sort)) {o : CodeIn L r u × TmIn u .bool}
    (ho : ∀ M, X0.Holds M d.fits → ∀ vs, Rels M L t ps vs (d.codes xs).val →
      (X.Holds M o.2.tm ↔ ((f.fits L.count).2 vs (Fittings.dflt ps)).1) ∧
        (X.Holds M o.2.tm → Rel M L X r (f.eval vs) o.1.val)) :
    CallClaim f hr X0 d xs X (CodeIn.term d.hr o.1, o.2) := fun M hf args hargs => by
  obtain ⟨e1, e2⟩ := term_eval f.args_isStructureFree htX huX xs ho hf args hargs
  refine ⟨e1, fun hc => ?_⟩
  rw [Fun.fn_app f f.args_isStructureFree hr, Ty.up_down]
  exact e2 hc

theorem HandlerDef.callIn_exact (hd : d.Ok X0 f.toClosure) (hr : r.isStructureFree T = true) {t : TermTable}
    (h0 : X0.Le t) (xs : ItemsIn t (ps.map L.sort)) :
    (HandlerDef.callIn hd h0 xs).Keeps fun X o => CallClaim f hr X0 d xs X o :=
  Build.Keeps.bind (HandlerDef.call_exact hd h0 _) fun h1 _ ho X hX => term_means hr (by le_chain) hX xs (ho X hX)

theorem HandlerDef.callOpenIn_exact (hd : d.Ok X0 f.toClosure) (hr : r.isStructureFree T = true) {t : TermTable}
    (h0 : X0.Le t) (xs : ItemsIn t (ps.map L.sort)) :
    (HandlerDef.callOpenIn hd h0 xs).Keeps fun X o => CallClaim f hr X0 d xs X o :=
  Build.Keeps.bind (HandlerDef.callOpen_exact hd h0 _) fun h1 _ ho X hX => term_means hr (by le_chain) hX xs (ho X hX)

/-- `callOpenIn` of a function that gives requests: where the function's closure fits, the condition is exact for its
application's fitting and, where it holds, the result is what it gives. -/
theorem HandlerDef.callOpenIn_apply {f : RequestFun T ps r} (hd : d.Ok X0 f.toClosure) {t : TermTable}
    (h0 : X0.Le t) (xs : ItemsIn t (ps.map L.sort)) :
    (HandlerDef.callOpenIn hd h0 xs).Keeps fun X o => ∀ M, X0.Holds M d.fits → ∀ args : (Ty.tuple ps).den0 T,
      RelStructureFrees L ps args (xs.val.dens X M) → (X.Holds M o.2.tm ↔ f.appFits L.count args) ∧
        (X.Holds M o.2.tm → RelV (T := T) L r (f.apply args) (X.den M o.1.id)) :=
  Build.Keeps.bind (HandlerDef.callOpen_exact hd h0 _) fun h1 _ ho X hX _ hf args hargs =>
    term_eval f.hps (by le_chain) hX xs (ho X hX) hf args hargs

/-- A term of a boolean's value holds exactly where it is `true`. -/
theorem holds_of_relV_bool {X : TermTable} {M : SolverModel} {x : Tm (L.sort Ty.bool)} {y : Ty.bool.den0 T}
    (h : RelV (T := T) L Ty.bool (Ty.up Ty.bool rfl y) (X.den M x.id)) : X.Holds M x ↔ Ty.toBool y = true := by
  have hb := (RelWith_bool L).1 h
  simp only [Holds, hb]
  rcases y with _ | _ | e <;> rfl
end

theorem G.keyQs_keeps {M : SolverModel} {L : Layout T} {ss : List SmtSort} {t : TermTable} {α : Type} {k : Ty}
    {eq : EqIn (L.sort k) t} (heq : EqMeans (T := T) M L k eq.val) (S : SlotsIn t (L.sort k :: ss))
    (key : TmIn t (L.sort k)) {E : α → List Val → Prop} (π : α → k.den T)
    (hE : ∀ y vs, E y vs → ∃ z rest, vs = z :: rest ∧ RelV L k (π y) z) :
    (G.keyQs eq S key).Keeps fun X qs => ∀ x sv ys, RelV L k x (X.den M key.id) → SlotsDen X M S.val sv →
      Holds2 E ys sv → Aligned X M E (fun y => k.deq T (π y) x) S.val qs.val sv ys :=
  (G.mapT_keeps (R := fun sl X q => ∀ x y, RelV L k x (X.den M key.id) → E y (sl.2.dens X M) →
      X.den M q.id = .bool (k.deq T (π y) x)) _ _ fun sl hsl _ h => (heq _ _ _).mono fun X _ hq x y hx he => by
        obtain ⟨z, r, hz, hzr⟩ := hE y _ he
        obtain ⟨f, a, rest⟩ := sl
        simp only [SlotItems.dens, List.cons.injEq] at hz
        exact hq (π y) x (hz.1 ▸ hzr) hx).mono fun X _ h x sv ys hx hS hy =>
    aligned_forall2 _ (fun _ _ y hq _ he => hq x y hx he) hS hy h

end Tazuna.Smt
