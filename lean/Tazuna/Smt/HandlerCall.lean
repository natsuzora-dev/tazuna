import Tazuna.Smt.RuleCode
import Tazuna.Smt.SlotBuild

/-! A handler's call on terms of a table. The call itself is the expression encoder's, untyped until it is; what it
claims is stated here once, over structure-free values, for the builders that call a service's functions. -/

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir TermTable

section
variable {L : Layout} {ps : List Ty} {r : Ty}

theorem Codes.ofItems?_isSome : (ps : List Ty) → ps.all Ty.termCoded = true → (xs : SlotItems (ps.map L.sort)) →
    (Codes.ofItems? ps xs).isSome
  | [], _, _ => rfl
  | t :: ts, h, (x, xs) => by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (Code.ofSorted?_isSome t (all_termCoded_cons h).1 x)
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.1 (Codes.ofItems?_isSome ts (all_termCoded_cons h).2 xs)
    simp only [Codes.ofItems?, hc, hcs]; rfl

/-- A handler's arguments as codes. -/
def HandlerDef.args (d : HandlerDef L ps r) (xs : SlotItems (ps.map L.sort)) : Codes L ps :=
  (Codes.ofItems? ps xs).get (Codes.ofItems?_isSome ps d.hps xs)

theorem HandlerDef.args_eq (d : HandlerDef L ps r) (xs : SlotItems (ps.map L.sort)) :
    Codes.ofItems? ps xs = some (d.args xs) :=
  (Option.some_get _).symm

/-- A call's result as its term, and its condition. -/
def HandlerDef.outIn (d : HandlerDef L ps r) {t : TermTable} (o : Code L r × Tm .bool) (h : Code.Valid t r o.1)
    (h' : o.2.Valid t) : TmIn t (L.sort r) × TmIn t .bool :=
  (⟨(Code.sorted r o.1 d.hr).id, h.sorted (Code.sorted?_eq (h := d.hr))⟩, ⟨o.2.id, h'⟩)

/-- The handler `d`, defined in `X0`, called on `xs`: its result and its application's fitting condition. -/
def HandlerDef.callIn {f : Closure T (.fn ps r)} {d : HandlerDef L ps r} {X0 : TermTable} (hd : d.Ok X0 f)
    {t : TermTable} (h0 : X0.Le t) (xs : ItemsIn t (ps.map L.sort)) :
    Grown t fun u => TmIn u (L.sort r) × TmIn u .bool :=
  (B.grown _ (HandlerDef.call_exact hd h0 (codes_valid_ofItems (d.args_eq xs.items) xs.valid))).bind fun _ o =>
  .pure (d.outIn o.val (o.holds _ (.refl _)).1 (o.holds _ (.refl _)).2.1)

/-- `callIn` with its result opened, as `HandlerDef.callOpen`. -/
def HandlerDef.callOpenIn {f : Closure T (.fn ps r)} {d : HandlerDef L ps r} {X0 : TermTable} (hd : d.Ok X0 f)
    {t : TermTable} (h0 : X0.Le t) (xs : ItemsIn t (ps.map L.sort)) :
    Grown t fun u => TmIn u (L.sort r) × TmIn u .bool :=
  (B.grown _ (HandlerDef.callOpen_exact hd h0 (codes_valid_ofItems (d.args_eq xs.items) xs.valid))).bind fun _ o =>
  .pure (d.outIn o.val (o.holds _ (.refl _)).1 (o.holds _ (.refl _)).2.1)

/-- What a call of `f`'s definition on `xs` claims at `X`: where `f`'s closure fits, the condition is exact for its
application's fitting at the values `xs` stand for and, where it holds, the result is `f`'s there. -/
def CallClaim (f : Fun T (.fn ps r)) (hr : r.isStructureFree T = true) (X0 : TermTable) (d : HandlerDef L ps r)
    {t : TermTable} (xs : ItemsIn t (ps.map L.sort)) (X : TermTable) {u : TermTable}
    (o : TmIn u (L.sort r) × TmIn u .bool) : Prop :=
  ∀ M, X0.Holds M d.fits → ∀ args : (Ty.tuple ps).den0 T, RelStructureFrees L ps args (xs.items.dens X M) →
    (X.Holds M o.2.tm ↔ f.appFits L.count args) ∧
    (X.Holds M o.2.tm → RelV (T := T) L r (Ty.up r hr (f.fn args)) (X.den M o.1.id))

variable {f : Fun T (.fn ps r)} {d : HandlerDef L ps r} {X0 : TermTable}

/-- What a call of the closure `f`'s definition claims at `X`, over structure-free arguments. -/
theorem HandlerDef.outIn_eval {f : Closure T (.fn ps r)} (hps : (Ty.tuple ps).isStructureFree T = true)
    {t u X : TermTable} (htX : t.Le X) (xs : ItemsIn t (ps.map L.sort)) {o : Code L r × Tm .bool}
    {h : Code.Valid u r o.1} {h' : o.2.Valid u}
    (ho : ∀ M, X0.Holds M d.fits → ∀ vs, Rels M L t ps vs (d.args xs.items) →
      (X.Holds M o.2 ↔ ((f.fits L.count).2 vs (Fittings.dflt ps)).1) ∧ (X.Holds M o.2 → Rel M L X r (f.eval vs) o.1))
    {M : SolverModel} (hf : X0.Holds M d.fits) (args : (Ty.tuple ps).den0 T)
    (hargs : RelStructureFrees L ps args (xs.items.dens X M)) :
    (X.Holds M (d.outIn o h h').2.tm ↔ ((f.fits L.count).2 (Ty.up (.tuple ps) hps args) (Fittings.dflt ps)).1) ∧
    (X.Holds M (d.outIn o h h').2.tm →
      RelV (T := T) L r (f.eval (Ty.up (.tuple ps) hps args)) (X.den M (d.outIn o h h').1.id)) := by
  rw [SlotItems.dens_le htX M xs.valid] at hargs
  obtain ⟨e1, e2⟩ := ho M hf _ (rels_ofItems (d.args_eq xs.items) _ xs.valid (relStructureFrees_up ps hps args _ hargs))
  exact ⟨e1, fun hc => ((rel_sorted (h := d.hr) _).1 (e2 hc)).2⟩

theorem HandlerDef.outIn_means (hr : r.isStructureFree T = true) {t u X : TermTable} (htX : t.Le X)
    (xs : ItemsIn t (ps.map L.sort)) {o : Code L r × Tm .bool} {h : Code.Valid u r o.1} {h' : o.2.Valid u}
    (ho : ∀ M, X0.Holds M d.fits → ∀ vs, Rels M L t ps vs (d.args xs.items) →
      (X.Holds M o.2 ↔ ((f.fits L.count).2 vs (Fittings.dflt ps)).1) ∧ (X.Holds M o.2 → Rel M L X r (f.eval vs) o.1)) :
    CallClaim f hr X0 d xs X (d.outIn o h h') := fun M hf args hargs => by
  obtain ⟨e1, e2⟩ := outIn_eval f.args_isStructureFree htX xs (h := h) (h' := h') ho hf args hargs
  refine ⟨e1, fun hc => ?_⟩
  rw [Fun.fn_app f f.args_isStructureFree hr, Ty.up_down]
  exact e2 hc

theorem HandlerDef.callIn_keeps (hd : d.Ok X0 f.toClosure) (hr : r.isStructureFree T = true) {t : TermTable}
    (h0 : X0.Le t) (xs : ItemsIn t (ps.map L.sort)) :
    (HandlerDef.callIn hd h0 xs).Keeps fun X o => CallClaim f hr X0 d xs X o :=
  Grown.Keeps.bind (B.grown_keeps _ _) fun h1 _ ho X hX =>
    outIn_means hr (h1.trans hX) xs (h := (ho _ (.refl _)).1) (ho X hX).2.2

theorem HandlerDef.callOpenIn_keeps (hd : d.Ok X0 f.toClosure) (hr : r.isStructureFree T = true) {t : TermTable}
    (h0 : X0.Le t) (xs : ItemsIn t (ps.map L.sort)) :
    (HandlerDef.callOpenIn hd h0 xs).Keeps fun X o => CallClaim f hr X0 d xs X o :=
  Grown.Keeps.bind (B.grown_keeps _ _) fun h1 _ ho X hX =>
    outIn_means hr (h1.trans hX) xs (h := (ho _ (.refl _)).1) (ho X hX).2.2

/-- `callOpenIn` of a function that gives requests: where the function's closure fits, the condition is exact for its
application's fitting and, where it holds, the result is what it gives. -/
theorem HandlerDef.callOpenIn_apply {f : RequestFun T ps r} (hd : d.Ok X0 f.toClosure) {t : TermTable}
    (h0 : X0.Le t) (xs : ItemsIn t (ps.map L.sort)) :
    (HandlerDef.callOpenIn hd h0 xs).Keeps fun X o => ∀ M, X0.Holds M d.fits → ∀ args : (Ty.tuple ps).den0 T,
      RelStructureFrees L ps args (xs.items.dens X M) → (X.Holds M o.2.tm ↔ f.appFits L.count args) ∧
        (X.Holds M o.2.tm → RelV (T := T) L r (f.apply args) (X.den M o.1.id)) :=
  Grown.Keeps.bind (B.grown_keeps _ _) fun h1 _ ho X hX _ hf args hargs =>
    outIn_eval f.hps (h1.trans hX) xs (h := (ho _ (.refl _)).1) (h' := (ho _ (.refl _)).2.1) (ho X hX).2.2 hf args hargs

/-- A term of a boolean's value holds exactly where it is `true`. -/
theorem holds_of_relV_bool {X : TermTable} {M : SolverModel} {x : Tm (L.sort Ty.bool)} {y : Ty.bool.den0 T}
    (h : RelV (T := T) L Ty.bool (Ty.up Ty.bool rfl y) (X.den M x.id)) : X.Holds M x ↔ Ty.toBool y = true := by
  have hb := (RelWith_bool L).1 h
  simp only [Holds, hb]
  rcases y with _ | _ | e <;> rfl
end

section
variable (M : SolverModel) (L : Layout)

/-- `eq` tells related values' equality. -/
def EqMeans (t : Ty) (eq : Fn (fun u => TmIn u (L.sort t) × TmIn u (L.sort t)) (TmIn · .bool)) : Prop := ∀ {u : TermTable} (h : eq.ok u) (a b : TmIn u (L.sort t)),
  (eq.run h (a, b)).Keeps fun X r => ∀ (x y : t.den T), RelV L t x (X.den M a.id) → RelV L t y (X.den M b.id) →
    X.den M r.id = .bool (Ty.deq T t x y)
end

section
variable {L : Layout} {t : Ty} {X0 : TermTable} {eq : EqT (L.sort t)}

/-- The equality `eq`, defined in `X0`, on terms of a table. -/
def eqIn (heq : ∀ M, EqOk T M L X0 t eq) : EqIn (L.sort t) X0 :=
  ⟨⟨fun u => X0.Le u, fun h hle => h.trans hle, fun {u} h p =>
    (B.grown (eq p.1.tm p.2.tm) (Made.forall_models fun M => heq M u p.1.tm p.2.tm h p.1.valid p.2.valid)).bind fun _ r =>
    .pure ⟨r.val.id, (r.holds _ (.refl _) .arbitrary).1⟩⟩, .refl X0⟩

theorem eqIn_means (heq : ∀ M, EqOk T M L X0 t eq) (M : SolverModel) : EqMeans (T := T) M L t (eqIn heq).val :=
  fun {_} _ _ _ => by
    simp only [eqIn]
    exact Grown.Keeps.bind (B.grown_keeps _ _) fun _ _ hr X hX => (hr X hX M).2

end

theorem G.keyQs_keeps {M : SolverModel} {L : Layout} {ss : List SmtSort} {t : TermTable} {α : Type} {k : Ty}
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

section
variable {L : Layout}

/-- The rules applied to a term, in place: each rule's condition by name, and their fitting condition. -/
def RulesCode.applyIn {d : Ty} (hd : d.isStructureFree T = true) {hdT : d.termCoded = true} {rs : List (RuleV T d)}
    {X0 : TermTable} (inv : RulesCode L d) (hinv : RulesCode.Ok X0 rs inv) {t : TermTable} (hX : X0.Le t)
    (data : TmIn t (L.sort d)) : Grown t (fun u => RulesIn u × TmIn u .bool) :=
  (B.grown _ (RulesCode.apply_made hd hinv hX (Code.Valid.ofSorted hdT data.valid))).bind fun _ r =>
  have hr : r.val.2.Valid _ ∧ ∀ p ∈ r.val.1, p.2.Valid _ := ⟨(r.holds _ (.refl _)).1, (r.holds _ (.refl _)).2.1⟩
  .pure (⟨r.val.1, hr.2⟩, ⟨r.val.2.id, hr.1⟩)

/-- What `RulesCode.apply_made` says, for a term related to a value. -/
theorem RulesCode.applyIn_keeps {d : Ty} (hd : d.isStructureFree T = true) {hdT : d.termCoded = true}
    {rs : List (RuleV T d)} {X0 : TermTable} (inv : RulesCode L d) (hinv : RulesCode.Ok X0 rs inv) {t : TermTable}
    (hX : X0.Le t) (data : TmIn t (L.sort d)) :
    (RulesCode.applyIn hd (hdT := hdT) inv hinv hX data).Keeps fun X r =>
      ∀ M, RuleV.fits L.count rs → ∀ dat, RelV (T := T) L d (Ty.up _ hd dat) (X.den M data.id) →
        (X.Holds M r.2.tm ↔ RuleV.appFits L.count rs dat) ∧
        (X.Holds M r.2.tm → brokenIn X M r.1.val = Step.broken (rulesAt rs dat)) := by
  unfold RulesCode.applyIn
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t1} h1 r hr => fun X hX => ?_
  dsimp only [Grown.pure]
  intro M hf dat hdat
  exact (hr X hX).2.2 M hf dat ((rel_ofSorted _).2 ⟨data.valid, by
    erw [← TermTable.den_le (h1.trans hX) M data.valid.1]; exact hdat⟩)

end

end Tazuna.Smt
