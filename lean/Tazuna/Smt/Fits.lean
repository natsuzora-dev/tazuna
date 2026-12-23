import Tazuna.Semantics.Eval

/-! What it is for a value to fit the layout; for a function, at each application (`Fitting`). -/

namespace Tazuna.Smt

variable {T : Ir.Signatures}

open Tazuna.Ir

mutual
def Fitting (T : Ir.Signatures) : Ty → Type
  | .fn ps r => Ty.dens T ps → Fittings T ps → Prop × Fitting T r
  | .dsl _ _ | .list _ | .int | .str | .tuple _ | .adt .. | .param _ | .bag _ | .table .. | .point _ | .id | .span | .bool => Unit
def Fittings (T : Ir.Signatures) : List Ty → Type
  | [] => Unit
  | t :: ts => Fitting T t × Fittings T ts
end

mutual
def Fitting.dflt : (t : Ty) → Fitting T t
  | .fn _ r => fun _ _ => (True, Fitting.dflt r)
  | .dsl _ _ | .list _ | .int | .str | .tuple _ | .adt .. | .param _ | .bag _ | .table .. | .point _ | .id | .span | .bool => ()
def Fittings.dflt : (ts : List Ty) → Fittings T ts
  | [] => ()
  | t :: ts => (Fitting.dflt t, Fittings.dflt ts)
end

def Fittings.append : {a b : List Ty} → Fittings T a → Fittings T b → Fittings T (a ++ b)
  | [], _, (), ys => ys
  | _ :: _, _, (x, xs), ys => (x, Fittings.append xs ys)

def _root_.Tazuna.Ir.Var.ft : {Γ : List Ty} → {t : Ty} → Var Γ t → Fittings T Γ → Fitting T t
  | _ :: _, _, .here, (x, _) => x
  | _ :: _, _, .there v, (_, xs) => v.ft xs

def _root_.Tazuna.Ir.Pat.fts {t : Ty} : {Δ : List Ty} → Pat T t Δ → Fitting T t → Fittings T Δ
  | _, .bind, x => (x, ())
  | _, .as p, x => Fittings.append (p.fts x) (x, ())
  | Δ, _, _ => Fittings.dflt Δ

def allFit {α : Type} (xs : List α) (P : α → Prop) : Prop := ∀ x ∈ xs, P x

def insertsFit {k v : Carrier} (eq : k.1 → k.1 → Bool) (heq : eq = k.2) (n : Nat) :
    List (k.1 × v.1 × Unit) → (Carrier.table k v).1 → Prop
  | [], _ => True
  | (key, val, ()) :: ps, t =>
    (Builtin.tableInsert eq heq key val t).1.length ≤ n ∧ insertsFit eq heq n ps (Builtin.tableInsert eq heq key val t)

section
variable (S : Ty → Nat)

def _root_.Tazuna.Ir.Prim.fits : (p : Prim) → (args : List Ty) → p.ok T args = true → Fitting T (p.ty.inst args)
  | .bagFromList, args, _ => fun (xs, ()) _ => (xs.length ≤ S (.bag ((Ty.param 0).inst args)), ())
  | .bagInsert, args, _ => fun (xs, _, ()) _ => (xs.length + 1 ≤ S (.bag ((Ty.param 0).inst args)), ())
  | .bagFilter, _, _ | .bagCount, _, _ | .bagSum, _, _ | .bagAny, _, _ | .bagAll, _, _ | .bagMinBy, _, _
  | .bagMaxBy, _, _ => fun (xs, _, ()) (_, ff, ()) => (allFit xs (fun x => (ff (x, ()) (Fitting.dflt _, ())).1), ())
  | .bagMap, args, _ => fun (xs, _, ()) (_, ff, ()) =>
    (allFit xs (fun x => (ff (x, ()) (Fitting.dflt _, ())).1) ∧ xs.length ≤ S (.bag ((Ty.param 1).inst args)), ())
  | .tableFilter, _, _ | .tableCount, _, _ | .tableAny, _, _ | .tableAll, _, _ => fun (t, _, ()) (_, ff, ()) =>
    (allFit t.1 (fun e => (ff (e.1, e.2, ()) (Fitting.dflt _, Fitting.dflt _, ())).1), ())
  | .tableMap, args, _ => fun (t, _, ()) (_, ff, ()) =>
    (allFit t.1 (fun e => (ff (e.1, e.2, ()) (Fitting.dflt _, Fitting.dflt _, ())).1) ∧
      t.1.length ≤ S (.table ((Ty.param 0).inst args) ((Ty.param 2).inst args)), ())
  | .tableKeys, args, _ => fun (t, ()) _ => (t.1.length ≤ S (.bag ((Ty.param 0).inst args)), ())
  | .tableValues, args, _ => fun (t, ()) _ => (t.1.length ≤ S (.bag ((Ty.param 1).inst args)), ())
  | .tableInsert, args, _ => fun (t, k, v, ()) _ =>
    ((Builtin.tableInsert (Ty.eqV T _) (Ty.eqV_eq ((Ty.param 0).inst args)) k v t).1.length ≤ S (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args)), ())
  | .tableFromList, args, _ => fun (pairs, ()) _ =>
    (insertsFit (Ty.eqV T _) (Ty.eqV_eq ((Ty.param 0).inst args)) (S (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args))) pairs Builtin.tableEmpty, ())
  | .require, _, _ => fun (holds, _, _, ()) (_, _, fn, ()) => (if Ty.toBool holds then (fn () ()).1 else True, ())
  | .tableLookup, args, _ => fun (t, k, _, _, ()) (_, _, _, fn, ()) =>
    (match lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 with
      | .some v => (fn (v, ()) (Fitting.dflt _, ())).1
      | .none => True, ())
  | p, args, _ => Fitting.dflt (p.ty.inst args)

variable {k : Nat} (look : {t : Ty} → T.GlobalBelow k t → t.den T) (gf : {t : Ty} → T.GlobalBelow k t → Prop × Fitting T t)

mutual
def ExprAt.fits {Γ : List Ty} {t : Ty} : Expr T k Γ t → Ty.dens T Γ → Fittings T Γ → Prop × Fitting T t
  | .int _, _, _ | .str _, _, _ | .bool _, _, _ => (True, Fitting.dflt _)
  | .var v, _, φ => (True, v.ft φ)
  | .global v, _, _ => gf v
  | .ctor _ es _, ρ, φ | .tuple es _, ρ, φ | .close _ es _, ρ, φ => ((ExprsAt.fits es ρ φ).1, Fitting.dflt _)
  | .field _ _ _ e _, ρ, φ | .index e _ _, ρ, φ | .not e, ρ, φ | .neg e, ρ, φ => ((ExprAt.fits e ρ φ).1, Fitting.dflt _)
  | .update _ e p _, ρ, φ => ((ExprAt.fits e ρ φ).1 ∧ PatchAt.fits p ρ φ, Fitting.dflt _)
  | .call f args, ρ, φ =>
    let r := (ExprAt.fits f ρ φ).2 (ExprsAt.eval look args ρ) (ExprsAt.fits args ρ φ).2
    ((ExprAt.fits f ρ φ).1 ∧ (ExprsAt.fits args ρ φ).1 ∧ r.1, r.2)
  | .lam body, ρ, φ => (True, fun xs φs => ExprAt.fits body (Dens.append xs ρ) (Fittings.append φs φ))
  | .let_ e body, ρ, φ =>
    let b := ExprAt.fits body (ExprAt.eval look e ρ, ρ) ((ExprAt.fits e ρ φ).2, φ)
    ((ExprAt.fits e ρ φ).1 ∧ b.1, b.2)
  | .case e cs hc _, ρ, φ =>
    let x := ExprAt.eval look e ρ
    let b := ClausesAt.fits cs ρ φ x (ExprAt.fits e ρ φ).2 (hc.sound x)
    ((ExprAt.fits e ρ φ).1 ∧ b.1, b.2)
  | .list (t := u) items _, ρ, φ => (ItemsAt.fits items ρ φ ∧ (ItemsAt.eval look items ρ).length ≤ S (.list u), ())
  | .bin _ l r _, ρ, φ => ((ExprAt.fits l ρ φ).1 ∧ (ExprAt.fits r ρ φ).1, Fitting.dflt _)
  | .prim p args h _, _, _ => (True, p.fits S args h)
  | .closeRequest .., _, _ => (True, Fitting.dflt _)
def ExprsAt.fits {Γ : List Ty} {ts : List Ty} : Exprs T k Γ ts → Ty.dens T Γ → Fittings T Γ → Prop × Fittings T ts
  | .nil, _, _ => (True, ())
  | .cons e es, ρ, φ => ((ExprAt.fits e ρ φ).1 ∧ (ExprsAt.fits es ρ φ).1, ((ExprAt.fits e ρ φ).2, (ExprsAt.fits es ρ φ).2))
def ItemsAt.fits {Γ : List Ty} {t : Ty} : Items T k Γ t → Ty.dens T Γ → Fittings T Γ → Prop
  | .nil, _, _ => True
  | .cons e es, ρ, φ => (ExprAt.fits e ρ φ).1 ∧ ItemsAt.fits es ρ φ
def PatchAt.fits {Γ : List Ty} {ts : List Ty} : Patch T k Γ ts → Ty.dens T Γ → Fittings T Γ → Prop
  | .nil, _, _ => True
  | .keep rest, ρ, φ => PatchAt.fits rest ρ φ
  | .set e rest, ρ, φ => (ExprAt.fits e ρ φ).1 ∧ PatchAt.fits rest ρ φ
def ClausesAt.fits {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses T k Γ t r sh ne → Ty.dens T Γ →
    Fittings T Γ → (x : t.den T) →
    Fitting T t → (∃ s ∈ sh, Shape.Matches t s x) → Prop × Fitting T r
  | .nil, _, _, _, _, h => False.elim (by simp at h)
  | .cons p body rest, ρ, φ, x, fx, h =>
    match hm : p.match x with
    | some δ => ExprAt.fits body (Dens.append δ ρ) (Fittings.append (p.fts fx) φ)
    | none => ClausesAt.fits rest ρ φ x fx (ClausesAt.skip hm h)
  | .guarded p guard body rest, ρ, φ, x, fx, h =>
    match p.match x with
    | some δ =>
      let pg := (ExprAt.fits guard (Dens.append δ ρ) (Fittings.append (p.fts fx) φ)).1
      if Ty.toBool (ExprAt.eval look guard (Dens.append δ ρ)) then
        let b := ExprAt.fits body (Dens.append δ ρ) (Fittings.append (p.fts fx) φ)
        (pg ∧ b.1, b.2)
      else
        let b := ClausesAt.fits rest ρ φ x fx h
        (pg ∧ b.1, b.2)
    | none => ClausesAt.fits rest ρ φ x fx h
end

end

/-- Whether a global's value is computed within the layout, and how its applications fit. -/
def _root_.Tazuna.Ir.Program.fits (T : Program) (S : Ty → Nat) {k : Nat} {t : Ty} (g : T.GlobalBelow k t) :
    Prop × Fitting T.toSignatures t :=
  ExprAt.fits S T.look (fun g' => T.fits S g') (T.code.global g) () ()
termination_by g.2.place
decreasing_by exact g'.2.place_lt

def _root_.Tazuna.Ir.Closure.fits {T : Program} (S : Ty → Nat) {t : Ty} (f : Closure T.toSignatures t) : Prop × Fitting T.toSignatures t :=
  ExprAt.fits S T.look (T.fits S) (T.code.site f.source).body (Ty.up _ f.source.hΓ f.env) (Fittings.dflt _)

end Tazuna.Smt
