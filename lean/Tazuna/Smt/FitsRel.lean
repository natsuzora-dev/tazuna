import Tazuna.Smt.Fits
import Tazuna.Semantics.Equivariance

/-! Related code on related values fits alike: whether each collection it makes stays within the counts, and so for each
application of a function it returns. -/

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {T T' : Signatures} {R : ValRen} {r : Ty}

variable (R) in
mutual
/-- Two functions' applications fit alike on related arguments. -/
def Fitting.Rel : (t : Ty) → Fitting T t → Fitting T' t → Prop
  | .fn ps r, f, g => ∀ xs ys φ ψ, Ty.relsV R ps xs ys → Fittings.Rel ps φ ψ →
      ((f xs φ).1 ↔ (g ys ψ).1) ∧ Fitting.Rel r (f xs φ).2 (g ys ψ).2
  | .dsl _ _, _, _ | .list _, _, _ | .int, _, _ | .str, _, _ | .tuple _, _, _ | .adt .., _, _ | .param _, _, _ | .bag _, _, _
  | .table .., _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => True
def Fittings.Rel : (ts : List Ty) → Fittings T ts → Fittings T' ts → Prop
  | [], _, _ => True
  | t :: ts, φ, ψ => Fitting.Rel t φ.1 ψ.1 ∧ Fittings.Rel ts φ.2 ψ.2
end

mutual
theorem Fitting.dflt_rel : (t : Ty) → Fitting.Rel (T := T) (T' := T') R t (Fitting.dflt t) (Fitting.dflt t)
  | .fn _ r => fun _ _ _ _ _ _ => ⟨.rfl, Fitting.dflt_rel r⟩
  | .dsl _ _ | .list _ | .int | .str | .tuple _ | .adt .. | .param _ | .bag _ | .table .. | .point _ | .id | .span | .bool => trivial
theorem Fittings.dflt_rel : (ts : List Ty) → Fittings.Rel (T := T) (T' := T') R ts (Fittings.dflt ts) (Fittings.dflt ts)
  | [] => trivial
  | t :: ts => ⟨Fitting.dflt_rel t, Fittings.dflt_rel ts⟩
end

theorem Fittings.append_rel : {a b : List Ty} → {φ : Fittings T a} → {φ' : Fittings T' a} → {ψ : Fittings T b} →
    {ψ' : Fittings T' b} → Fittings.Rel R a φ φ' → Fittings.Rel R b ψ ψ' → Fittings.Rel R (a ++ b) (φ.append ψ) (φ'.append ψ')
  | [], _, _, _, _, _, _, h => h
  | _ :: _, _, _, _, _, _, ⟨h1, h⟩, h' => ⟨h1, Fittings.append_rel h h'⟩

theorem _root_.Tazuna.Ir.Var.ft_rel : {Γ : List Ty} → {t : Ty} → (v : Var Γ t) → {φ : Fittings T Γ} → {ψ : Fittings T' Γ} →
    Fittings.Rel R Γ φ ψ → Fitting.Rel R t (v.ft φ) (v.ft ψ)
  | _ :: _, _, .here, _, _, h => h.1
  | _ :: _, _, .there v, _, _, h => v.ft_rel h.2

theorem _root_.Tazuna.Ir.Pat.fts_ctorOf {i : TypeName} {args Δ : List Ty} {vs : List (Alt Ty)} (h : TypeDecl.altsAt T i args = vs)
    (v : Fin vs.length) (ps : Pats T (vs.get v).tys Δ) (φ : Fitting T (.adt i args)) : (Pat.ctorOf h v ps).fts φ = Fittings.dflt Δ := by
  subst h; rfl

theorem _root_.Tazuna.Ir.Pat.Rel.fts {t : Ty} : {Δ : List Ty} → {p : Pat T t Δ} → {p' : Pat T' t Δ} → Pat.Rel p p' →
    {φ : Fitting T t} → {ψ : Fitting T' t} → Fitting.Rel R t φ ψ → Fittings.Rel R Δ (p.fts φ) (p'.fts ψ)
  | _, _, _, .bind, _, _, h => ⟨h, trivial⟩
  | _, _, _, .as hp, _, _, h => Fittings.append_rel (hp.fts h) ⟨h, trivial⟩
  | _, _, _, .ctor h h' v _, _, _, _ => by rw [Pat.fts_ctorOf h, Pat.fts_ctorOf h']; exact Fittings.dflt_rel _
  | _, _, _, .wild, _, _, _ | _, _, _, .int _, _, _, _ | _, _, _, .str _, _, _, _ | _, _, _, .bool _, _, _, _
  | _, _, _, .tuple _, _, _, _ => Fittings.dflt_rel _

theorem allFit_iff {α β : Type} {r : α → β → Prop} {P : α → Prop} {Q : β → Prop} (h : ∀ a b, r a b → (P a ↔ Q b)) :
    {xs : List α} → {ys : List β} → Multi r xs ys → (allFit xs P ↔ allFit ys Q) := by
  intro xs ys ⟨zs, hz, hp⟩
  have h1 : {xs : List α} → {zs : List β} → Forall2 r xs zs → (allFit xs P ↔ allFit zs Q) := by
    intro xs
    induction xs with
    | nil => intro zs hz; cases zs with
      | nil => simp [allFit]
      | cons => exact hz.elim
    | cons x xs ih => intro zs hz; cases zs with
      | nil => exact hz.elim
      | cons z zs => simpa [allFit] using and_congr (h _ _ hz.1) (ih hz.2)
  exact (h1 hz).trans ⟨fun h y hy => h y (hp.mem_iff.2 hy), fun h y hy => h y (hp.mem_iff.1 hy)⟩

theorem insertsFit_iff {K V : Ty} (hK : K.comparable T = true) (hK' : K.comparable T' = true) (n : Nat) :
    {ps : List (Ty.dens T [K, V])} → {ps' : List (Ty.dens T' [K, V])} → {t : (Ty.table K V).den T} → {t' : (Ty.table K V).den T'} →
    Forall2 (Ty.relsV R [K, V]) ps ps' → Ty.relV R (.table K V) t t' →
    (insertsFit (k := Ty.sem T K) (v := Ty.sem T V) (Ty.eqV T K) (Ty.eqV_eq K) n ps t ↔
      insertsFit (k := Ty.sem T' K) (v := Ty.sem T' V) (Ty.eqV T' K) (Ty.eqV_eq K) n ps' t')
  | [], [], _, _, _, _ => .rfl
  | (_, _, ()) :: _, (_, _, ()) :: _, _, _, ⟨⟨hk, hv, _⟩, h⟩, ht =>
    have hi := tableInsert_rel hK hK' ht hk hv
    and_congr (by rw [(Ty.relWith_table.1 hi).length_eq]) (insertsFit_iff hK hK' n h hi)
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => h.elim

theorem fits_iff {a : Ty} {f : Fitting T (.fn [a] r)} {g : Fitting T' (.fn [a] r)} (h : Fitting.Rel R (.fn [a] r) f g) {x : a.den T}
    {y : a.den T'} (hxy : Ty.relV R a x y) :
    (f (x, ()) (Fitting.dflt _, ())).1 ↔ (g (y, ()) (Fitting.dflt _, ())).1 :=
  (h _ _ _ _ ⟨hxy, trivial⟩ ⟨Fitting.dflt_rel _, trivial⟩).1

theorem fits_iff2 {a b : Ty} {f : Fitting T (.fn [a, b] r)} {g : Fitting T' (.fn [a, b] r)} (h : Fitting.Rel R (.fn [a, b] r) f g)
    {x : a.den T} {y : a.den T'} (hxy : Ty.relV R a x y) {x' : b.den T} {y' : b.den T'} (hxy' : Ty.relV R b x' y') :
    (f (x, x', ()) (Fitting.dflt _, Fitting.dflt _, ())).1 ↔ (g (y, y', ()) (Fitting.dflt _, Fitting.dflt _, ())).1 :=
  (h _ _ _ _ ⟨hxy, hxy', trivial⟩ ⟨Fitting.dflt_rel _, Fitting.dflt_rel _, trivial⟩).1

theorem allFit_rel {a : Ty} {f : Fitting T (.fn [a] r)} {g : Fitting T' (.fn [a] r)} (h : Fitting.Rel R (.fn [a] r) f g)
    {xs : List (a.den T)} {ys : List (a.den T')} (hxs : Multi (Ty.relV R a) xs ys) :
    allFit xs (fun x => (f (x, ()) (Fitting.dflt _, ())).1) ↔ allFit ys (fun y => (g (y, ()) (Fitting.dflt _, ())).1) :=
  allFit_iff (fun _ _ he => fits_iff h he) hxs

theorem allFit_rel2 {a b : Ty} {f : Fitting T (.fn [a, b] r)} {g : Fitting T' (.fn [a, b] r)} (h : Fitting.Rel R (.fn [a, b] r) f g)
    {xs : List (a.den T × b.den T)} {ys : List (a.den T' × b.den T')}
    (hxs : Multi (fun e e' => Ty.relV R a e.1 e'.1 ∧ Ty.relV R b e.2 e'.2) xs ys) :
    allFit xs (fun e => (f (e.1, e.2, ()) (Fitting.dflt _, Fitting.dflt _, ())).1) ↔
      allFit ys (fun e => (g (e.1, e.2, ()) (Fitting.dflt _, Fitting.dflt _, ())).1) :=
  allFit_iff (fun _ _ he => fits_iff2 h he.1 he.2) hxs

theorem le_iff_of_eq {a b n : Nat} (h : a = b) : a ≤ n ↔ b ≤ n := h ▸ .rfl

theorem _root_.Tazuna.Ir.Prim.fits_rel (S : Ty → Nat) (p : Prim) (args : List Ty) (h : p.ok T args = true) (h' : p.ok T' args = true) :
    Fitting.Rel R (p.ty.inst args) (p.fits S args h) (p.fits S args h') := by
  cases p with
  | bagFromList =>
    rintro ⟨xs, ⟨⟩⟩ ⟨ys, ⟨⟩⟩ _ _ ⟨hxs, -⟩ -
    exact ⟨le_iff_of_eq (forall2_length (Ty.relWith_list.1 hxs)), trivial⟩
  | bagInsert =>
    rintro ⟨xs, _, ⟨⟩⟩ ⟨ys, _, ⟨⟩⟩ _ _ ⟨hxs, -⟩ -
    exact ⟨le_iff_of_eq (congrArg (· + 1) (Ty.relWith_bag.1 hxs).length_eq), trivial⟩
  | bagFilter | bagCount | bagSum | bagAny | bagAll | bagMinBy | bagMaxBy =>
    rintro ⟨xs, _, ⟨⟩⟩ ⟨ys, _, ⟨⟩⟩ ⟨_, f, ⟨⟩⟩ ⟨_, g, ⟨⟩⟩ ⟨hxs, -⟩ ⟨-, hf, -⟩
    exact ⟨allFit_rel hf (Ty.relWith_bag.1 hxs), Fitting.dflt_rel _⟩
  | bagMap =>
    rintro ⟨xs, _, ⟨⟩⟩ ⟨ys, _, ⟨⟩⟩ ⟨_, f, ⟨⟩⟩ ⟨_, g, ⟨⟩⟩ ⟨hxs, -⟩ ⟨-, hf, -⟩
    have hx := Ty.relWith_bag.1 hxs
    exact ⟨and_congr (allFit_rel hf hx) (le_iff_of_eq hx.length_eq), trivial⟩
  | tableFilter | tableCount | tableAny | tableAll =>
    rintro ⟨xs, _, ⟨⟩⟩ ⟨ys, _, ⟨⟩⟩ ⟨_, f, ⟨⟩⟩ ⟨_, g, ⟨⟩⟩ ⟨hxs, -⟩ ⟨-, hf, -⟩
    exact ⟨allFit_rel2 hf (Ty.relWith_table.1 hxs), Fitting.dflt_rel _⟩
  | tableMap =>
    rintro ⟨xs, _, ⟨⟩⟩ ⟨ys, _, ⟨⟩⟩ ⟨_, f, ⟨⟩⟩ ⟨_, g, ⟨⟩⟩ ⟨hxs, -⟩ ⟨-, hf, -⟩
    have hx := Ty.relWith_table.1 hxs
    exact ⟨and_congr (allFit_rel2 hf hx) (le_iff_of_eq hx.length_eq), trivial⟩
  | tableKeys | tableValues =>
    rintro ⟨xs, ⟨⟩⟩ ⟨ys, ⟨⟩⟩ _ _ ⟨hxs, -⟩ -
    exact ⟨le_iff_of_eq (Ty.relWith_table.1 hxs).length_eq, trivial⟩
  | tableInsert =>
    rintro ⟨xs, k, v, ⟨⟩⟩ ⟨ys, k', v', ⟨⟩⟩ _ _ ⟨hxs, hk, hv, -⟩ -
    have hi := tableInsert_rel (Prim.comparableOf h rfl) (Prim.comparableOf h' rfl) hxs hk hv
    exact ⟨le_iff_of_eq (Ty.relWith_table.1 hi).length_eq, trivial⟩
  | tableFromList =>
    rintro ⟨xs, ⟨⟩⟩ ⟨ys, ⟨⟩⟩ _ _ ⟨hxs, -⟩ -
    exact ⟨insertsFit_iff (Prim.comparableOf h rfl) (Prim.comparableOf h' rfl) _
      (forall2_imp (fun _ _ => Ty.relWith_tuple.1) (Ty.relWith_list.1 hxs)) (Ty.relWith_table.2 Multi.nil), trivial⟩
  | require =>
    rintro ⟨c, _, _, ⟨⟩⟩ ⟨c', _, _, ⟨⟩⟩ ⟨_, _, f, ⟨⟩⟩ ⟨_, _, g, ⟨⟩⟩ ⟨hc, -⟩ ⟨-, -, hf, -⟩
    refine ⟨?_, trivial⟩
    show (if Ty.toBool c then (f () ()).1 else True) ↔ (if Ty.toBool c' then (g () ()).1 else True)
    rw [Ty.relV_bool hc]
    split
    · exact (hf _ _ _ _ trivial trivial).1
    · exact .rfl
  | tableLookup =>
    rintro ⟨t, k, _, _, ⟨⟩⟩ ⟨t', k', _, _, ⟨⟩⟩ ⟨_, _, _, f, ⟨⟩⟩ ⟨_, _, _, g, ⟨⟩⟩ ⟨ht, hk, -⟩ ⟨-, -, -, hf, -⟩
    refine ⟨?_, trivial⟩
    have hc : ((Ty.param 0).inst args).comparable T = true := Prim.comparableOf h rfl
    have hc' : ((Ty.param 0).inst args).comparable T' = true := Prim.comparableOf h' rfl
    have := lookup_rel hc hc' ht hk
    show (match lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 with
        | .some v => (f (v, ()) (Fitting.dflt _, ())).1 | .none => True) ↔
      (match lookupBy (Ty.deq T' ((Ty.param 0).inst args)) k' t'.1 with
        | .some v => (g (v, ()) (Fitting.dflt _, ())).1 | .none => True)
    revert this
    cases lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 <;>
      cases lookupBy (Ty.deq T' ((Ty.param 0).inst args)) k' t'.1 <;> intro hr <;> cases hr
    · exact .rfl
    · exact fits_iff hf (by assumption)
  | _ => exact Fitting.dflt_rel _

end

section
variable {T T' : Signatures} {R : ValRen} {k k' : Nat} (S : Ty → Nat)
variable {look : {t : Ty} → T.GlobalBelow k t → t.den T} {look' : {t : Ty} → T'.GlobalBelow k' t → t.den T'}
variable {gf : {t : Ty} → T.GlobalBelow k t → Prop × Fitting T t} {gf' : {t : Ty} → T'.GlobalBelow k' t → Prop × Fitting T' t}

/-- Two results of a walk agree: both computed within the counts or neither, and their applications fit alike. -/
def FitRel (R : ValRen) (t : Ty) (x : Prop × Fitting T t) (y : Prop × Fitting T' t) : Prop := (x.1 ↔ y.1) ∧ Fitting.Rel R t x.2 y.2

theorem ExprAt.fits_ctorOf {Γ : List Ty} {i : TypeName} {args : List Ty} {vs : List (Alt Ty)} (h : TypeDecl.altsAt T i args = vs)
    (v : Fin vs.length) (es : Exprs T k Γ (vs.get v).tys) (r : NodeRef) (ρ : Ty.dens T Γ) (φ : Fittings T Γ) :
    ExprAt.fits S look gf (ExprAt.ctorOf h v es r) ρ φ = ((ExprsAt.fits S look gf es ρ φ).1, Fitting.dflt _) := by
  subst h; rfl

end

end Tazuna.Smt

namespace Tazuna.Ir

open Tazuna.Smt

section
variable {T T' : Signatures} {R : ValRen} {k k' : Nat} (S : Ty → Nat)
variable {look : {t : Ty} → T.GlobalBelow k t → t.den T} {look' : {t : Ty} → T'.GlobalBelow k' t → t.den T'}
variable {gf : {t : Ty} → T.GlobalBelow k t → Prop × Fitting T t} {gf' : {t : Ty} → T'.GlobalBelow k' t → Prop × Fitting T' t}

mutual
theorem Expr.Rel.fits (hG : ∀ {t : Ty} {g : T.GlobalBelow k t} {g' : T'.GlobalBelow k' t}, g.name = g'.name →
    Ty.relV R t (look g) (look' g'))
    (hF : ∀ {t : Ty} {g : T.GlobalBelow k t} {g' : T'.GlobalBelow k' t}, g.name = g'.name → FitRel R t (gf g) (gf' g'))
    {Γ : List Ty} {t : Ty} : {e : Expr T k Γ t} → {e' : Expr T' k' Γ t} → Expr.Rel e e' →
    {ρ : Ty.dens T Γ} → {ρ' : Ty.dens T' Γ} → Ty.relsV R Γ ρ ρ' → {φ : Fittings T Γ} → {φ' : Fittings T' Γ} → Fittings.Rel R Γ φ φ' →
    FitRel R t (ExprAt.fits S look gf e ρ φ) (ExprAt.fits S look' gf' e' ρ' φ')
  | _, _, .int _, _, _, _, _, _, _ | _, _, .str _, _, _, _, _, _, _ | _, _, .bool _, _, _, _, _, _, _ => ⟨.rfl, trivial⟩
  | _, _, .var v, _, _, _, _, _, hφ => ⟨.rfl, v.ft_rel hφ⟩
  | _, _, .global hg, _, _, _, _, _, _ => hF hg
  | _, _, .ctor e e' v hes, _, _, h, _, _, hφ => by
    rw [ExprAt.fits_ctorOf, ExprAt.fits_ctorOf]
    exact ⟨(Exprs.Rel.fits hG hF hes h hφ).1, trivial⟩
  | _, _, .tuple hes, _, _, h, _, _, hφ => ⟨(Exprs.Rel.fits hG hF hes h hφ).1, trivial⟩
  | _, _, .close _ _ _ henv, _, _, h, _, _, hφ => ⟨(Exprs.Rel.fits hG hF henv h hφ).1, trivial⟩
  | _, _, .field _ _ _ _ he, _, _, h, _, _, hφ => ⟨(Expr.Rel.fits hG hF he h hφ).1, Fitting.dflt_rel _⟩
  | _, _, .index _ he, _, _, h, _, _, hφ => ⟨(Expr.Rel.fits hG hF he h hφ).1, Fitting.dflt_rel _⟩
  | _, _, .not he, _, _, h, _, _, hφ => ⟨(Expr.Rel.fits hG hF he h hφ).1, trivial⟩
  | _, _, .neg he, _, _, h, _, _, hφ => ⟨(Expr.Rel.fits hG hF he h hφ).1, trivial⟩
  | _, _, .update _ _ he hp, _, _, h, _, _, hφ => ⟨and_congr (Expr.Rel.fits hG hF he h hφ).1 (Patch.Rel.fits hG hF hp h hφ), trivial⟩
  | _, _, .call hf hargs, _, _, h, _, _, hφ =>
    have h1 := Expr.Rel.fits hG hF hf h hφ
    have h2 := Exprs.Rel.fits hG hF hargs h hφ
    have h3 := h1.2 _ _ _ _ (Exprs.Rel.eval hG hargs h) h2.2
    ⟨and_congr h1.1 (and_congr h2.1 h3.1), h3.2⟩
  | _, _, .lam hb, _, _, h, _, _, hφ =>
    ⟨.rfl, fun _ _ _ _ hxs hφs => Expr.Rel.fits hG hF hb (Dens.append_rel hxs h) (Fittings.append_rel hφs hφ)⟩
  | _, _, .let_ he hb, _, _, h, _, _, hφ =>
    have h1 := Expr.Rel.fits hG hF he h hφ
    have h2 := Expr.Rel.fits hG hF hb ⟨Expr.Rel.eval hG he h, h⟩ ⟨h1.2, hφ⟩
    ⟨and_congr h1.1 h2.1, h2.2⟩
  | _, _, .case he hcs, _, _, h, _, _, hφ =>
    have h1 := Expr.Rel.fits hG hF he h hφ
    have h2 := Clauses.Rel.fits hG hF hcs h hφ (Expr.Rel.eval hG he h) h1.2 _ _
    ⟨and_congr h1.1 h2.1, h2.2⟩
  | _, _, .list hi, _, _, h, _, _, hφ =>
    ⟨and_congr (Items.Rel.fits hG hF hi h hφ) (le_iff_of_eq (forall2_length (Items.Rel.eval hG hi h))), trivial⟩
  | _, _, .bin _ hl hr, _, _, h, _, _, hφ =>
    ⟨and_congr (Expr.Rel.fits hG hF hl h hφ).1 (Expr.Rel.fits hG hF hr h hφ).1, Fitting.dflt_rel _⟩
  | _, _, .prim p args ok ok' _, _, _, _, _, _, _ => ⟨.rfl, p.fits_rel S args ok ok'⟩
  | _, _, .closeRequest .., _, _, _, _, _, _ => ⟨.rfl, trivial⟩
theorem Exprs.Rel.fits (hG : ∀ {t : Ty} {g : T.GlobalBelow k t} {g' : T'.GlobalBelow k' t}, g.name = g'.name →
    Ty.relV R t (look g) (look' g'))
    (hF : ∀ {t : Ty} {g : T.GlobalBelow k t} {g' : T'.GlobalBelow k' t}, g.name = g'.name → FitRel R t (gf g) (gf' g'))
    {Γ ts : List Ty} : {es : Exprs T k Γ ts} → {es' : Exprs T' k' Γ ts} → Exprs.Rel es es' →
    {ρ : Ty.dens T Γ} → {ρ' : Ty.dens T' Γ} → Ty.relsV R Γ ρ ρ' → {φ : Fittings T Γ} → {φ' : Fittings T' Γ} → Fittings.Rel R Γ φ φ' →
    ((ExprsAt.fits S look gf es ρ φ).1 ↔ (ExprsAt.fits S look' gf' es' ρ' φ').1) ∧
      Fittings.Rel R ts (ExprsAt.fits S look gf es ρ φ).2 (ExprsAt.fits S look' gf' es' ρ' φ').2
  | _, _, .nil, _, _, _, _, _, _ => ⟨.rfl, trivial⟩
  | _, _, .cons he hes, _, _, h, _, _, hφ =>
    have h1 := Expr.Rel.fits hG hF he h hφ
    have h2 := Exprs.Rel.fits hG hF hes h hφ
    ⟨and_congr h1.1 h2.1, h1.2, h2.2⟩
theorem Items.Rel.fits (hG : ∀ {t : Ty} {g : T.GlobalBelow k t} {g' : T'.GlobalBelow k' t}, g.name = g'.name →
    Ty.relV R t (look g) (look' g'))
    (hF : ∀ {t : Ty} {g : T.GlobalBelow k t} {g' : T'.GlobalBelow k' t}, g.name = g'.name → FitRel R t (gf g) (gf' g'))
    {Γ : List Ty} {t : Ty} : {es : Items T k Γ t} → {es' : Items T' k' Γ t} → Items.Rel es es' →
    {ρ : Ty.dens T Γ} → {ρ' : Ty.dens T' Γ} → Ty.relsV R Γ ρ ρ' → {φ : Fittings T Γ} → {φ' : Fittings T' Γ} → Fittings.Rel R Γ φ φ' →
    (ItemsAt.fits S look gf es ρ φ ↔ ItemsAt.fits S look' gf' es' ρ' φ')
  | _, _, .nil, _, _, _, _, _, _ => .rfl
  | _, _, .cons he hes, _, _, h, _, _, hφ => and_congr (Expr.Rel.fits hG hF he h hφ).1 (Items.Rel.fits hG hF hes h hφ)
theorem Patch.Rel.fits (hG : ∀ {t : Ty} {g : T.GlobalBelow k t} {g' : T'.GlobalBelow k' t}, g.name = g'.name →
    Ty.relV R t (look g) (look' g'))
    (hF : ∀ {t : Ty} {g : T.GlobalBelow k t} {g' : T'.GlobalBelow k' t}, g.name = g'.name → FitRel R t (gf g) (gf' g'))
    {Γ ts : List Ty} : {p : Patch T k Γ ts} → {p' : Patch T' k' Γ ts} → Patch.Rel p p' →
    {ρ : Ty.dens T Γ} → {ρ' : Ty.dens T' Γ} → Ty.relsV R Γ ρ ρ' → {φ : Fittings T Γ} → {φ' : Fittings T' Γ} → Fittings.Rel R Γ φ φ' →
    (PatchAt.fits S look gf p ρ φ ↔ PatchAt.fits S look' gf' p' ρ' φ')
  | _, _, .nil, _, _, _, _, _, _ => .rfl
  | _, _, .keep hp, _, _, h, _, _, hφ => Patch.Rel.fits hG hF hp h hφ
  | _, _, .set he hp, _, _, h, _, _, hφ => and_congr (Expr.Rel.fits hG hF he h hφ).1 (Patch.Rel.fits hG hF hp h hφ)
theorem Clauses.Rel.fits (hG : ∀ {t : Ty} {g : T.GlobalBelow k t} {g' : T'.GlobalBelow k' t}, g.name = g'.name →
    Ty.relV R t (look g) (look' g'))
    (hF : ∀ {t : Ty} {g : T.GlobalBelow k t} {g' : T'.GlobalBelow k' t}, g.name = g'.name → FitRel R t (gf g) (gf' g'))
    {Γ : List Ty} {t r : Ty} {sh sh' : List Shape} {ne ne' : Bool} : {cs : Clauses T k Γ t r sh ne} →
    {cs' : Clauses T' k' Γ t r sh' ne'} → Clauses.Rel cs cs' → {ρ : Ty.dens T Γ} → {ρ' : Ty.dens T' Γ} → Ty.relsV R Γ ρ ρ' →
    {φ : Fittings T Γ} → {φ' : Fittings T' Γ} → Fittings.Rel R Γ φ φ' →
    {x : t.den T} → {y : t.den T'} → Ty.relV R t x y → {fx : Fitting T t} → {fy : Fitting T' t} → Fitting.Rel R t fx fy →
    (hx : ∃ s ∈ sh, Shape.Matches t s x) → (hy : ∃ s ∈ sh', Shape.Matches t s y) →
    FitRel R r (ClausesAt.fits S look gf cs ρ φ x fx hx) (ClausesAt.fits S look' gf' cs' ρ' φ' y fy hy)
  | _, _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, hx, _ => False.elim (by simp at hx)
  | _, _, .cons hp hb hrest, _, _, h, _, _, hφ, x, y, hxy, _, _, hf, hx, hy => by
    have hm := hp.match hxy
    unfold ClausesAt.fits
    split
    · next δ h1 =>
      split
      · next δ' h2 =>
        rw [h1, h2] at hm
        cases hm with
        | some hd => exact Expr.Rel.fits hG hF hb (Dens.append_rel hd h) (Fittings.append_rel (hp.fts hf) hφ)
      · next h2 => rw [h1, h2] at hm; cases hm
    · next h1 =>
      split
      · next δ' h2 => rw [h1, h2] at hm; cases hm
      · next h2 => exact Clauses.Rel.fits hG hF hrest h hφ hxy hf _ _
  | _, _, .guarded (p := p) (p' := p') hp hg hb hrest, _, _, h, _, _, hφ, x, y, hxy, _, _, hf, hx, hy => by
    have hm := hp.match hxy
    unfold ClausesAt.fits
    revert hm
    generalize p.match x = mx
    generalize p'.match y = my
    intro hm
    cases hm with
    | none => exact Clauses.Rel.fits hG hF hrest h hφ hxy hf _ _
    | some hd =>
      have hΓ := Dens.append_rel hd h
      have hΦ := Fittings.append_rel (hp.fts hf) hφ
      have h1 := Expr.Rel.fits hG hF hg hΓ hΦ
      dsimp only
      rw [Ty.relV_bool (Expr.Rel.eval hG hg hΓ)]
      split
      · have h2 := Expr.Rel.fits hG hF hb hΓ hΦ
        exact ⟨and_congr h1.1 h2.1, h2.2⟩
      · exact ⟨and_congr h1.1 (Clauses.Rel.fits hG hF hrest h hφ hxy hf _ _).1, (Clauses.Rel.fits hG hF hrest h hφ hxy hf _ _).2⟩
end

end

theorem Program.Rel.fits {T T' : Program} (hT : Program.Rel T T') {R : ValRen} (S : Ty → Nat) {k k' : Nat} {t : Ty}
    (g : T.GlobalBelow k t) (g' : T'.GlobalBelow k' t) (h : g.name = g'.name) : FitRel R t (T.fits S g) (T'.fits S g') := by
  rw [Program.fits, Program.fits]
  exact Expr.Rel.fits S (fun h => hT.look _ _ h) (fun {_ g1 g1'} h => hT.fits S g1 g1' h) (hT.global g.any g'.any h) trivial trivial
termination_by g.2.place
decreasing_by exact g1.2.place_lt

theorem Closure.Rel.fits {T T' : Program} (hT : Program.Rel T T') {R : ValRen} (S : Ty → Nat) {t : Ty} {f : Closure T t}
    {g : Closure T' t} (h : Closure.Rel R f g) : FitRel R t (f.fits S) (g.fits S) := by
  obtain ⟨hs, he⟩ := h
  exact Expr.Rel.fits S (fun h => hT.look _ _ h) (fun h => hT.fits S _ _ h) (hT.site _ _ hs)
    (Ty.relWith_tuple.1 ((Ty.relV_up (.tuple _) _ _ _ _).2 he)) (Fittings.dflt_rel _)

end Tazuna.Ir
