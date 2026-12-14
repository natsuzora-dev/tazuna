import Tazuna.Semantics.Builtin
import Tazuna.Semantics.Match

namespace Tazuna.Ir

def intLt (a b : Int) : Bool := decide (a < b)
def intLe (a b : Int) : Bool := decide (a ≤ b)

def BinOp.eval {a b c : Ty} : BinOp a b c → a.den → b.den → c.den
  | .add, x, y => @HAdd.hAdd Int Int Int _ x y
  | .sub, x, y => @HSub.hSub Int Int Int _ x y
  | .mul, x, y => @HMul.hMul Int Int Int _ x y
  | .div, x, y => Gleam.div x y
  | .mod, x, y => Gleam.mod x y
  | .lt, x, y => Ty.ofBool (intLt x y)
  | .le, x, y => Ty.ofBool (intLe x y)
  | .gt, x, y => Ty.ofBool (intLt y x)
  | .ge, x, y => Ty.ofBool (intLe y x)
  | .and, x, y => Ty.ofBool (Ty.toBool x && Ty.toBool y)
  | .or, x, y => Ty.ofBool (Ty.toBool x || Ty.toBool y)
  | .concat, x, y => Str.append x y
  | @BinOp.eq t _, x, y => Ty.ofBool (t.deq x y)
  | @BinOp.ne t _, x, y => Ty.ofBool (!t.deq x y)

theorem ClausesAt.skip {t : Ty} {Δ : List Ty} {sh : List Shape} {p : Pat t Δ} {x : t.den} (hm : p.match x = none)
    (h : ∃ s ∈ p.shape :: sh, Shape.Matches t s x) : ∃ s ∈ sh, Shape.Matches t s x := by
  obtain ⟨s, hs, m⟩ := h
  cases hs with
  | head => have := Pat.match_of_matches p x m; simp [hm] at this
  | tail _ hs => exact ⟨s, hs, m⟩

section
variable {G : List Ty} (D : Defs G) (look : {t : Ty} → Var G t → t.den)

mutual
def ExprAt.eval {Γ : List Ty} {t : Ty} : Expr G Γ t → Ty.dens Γ → t.den
  | .int n, _ => n
  | .str s, _ => s
  | .bool b, _ => Ty.ofBool b
  | .var v, ρ => v.get ρ
  | .global v, _ => look v
  | .ctor v es _, ρ => Alts.inj v (ExprsAt.eval es ρ)
  | .field _ k hk e _, ρ =>
    let ⟨v, fs⟩ := Alts.view (ExprAt.eval e ρ)
    Dens.field fs k (hk _ (List.get_mem _ v))
  | .index e k _, ρ => Dens.get (ExprAt.eval e ρ) k
  | .update e p _, ρ => Alts.inj ⟨0, by simp⟩ (PatchAt.eval p ρ (Alts.only (ExprAt.eval e ρ)))
  | .call f args, ρ => ExprAt.eval f ρ (ExprsAt.eval args ρ)
  | .lam body, ρ => fun xs => ExprAt.eval body (Dens.append xs ρ)
  | .let_ e body, ρ => ExprAt.eval body (ExprAt.eval e ρ, ρ)
  | .case e cs hc _, ρ =>
    let x := ExprAt.eval e ρ
    ClausesAt.eval cs ρ x (hc.sound x)
  | .list items _, ρ => ItemsAt.eval items ρ
  | .tuple es _, ρ => ExprsAt.eval es ρ
  | .bin op l r _, ρ => op.eval (ExprAt.eval l ρ) (ExprAt.eval r ρ)
  | .not e, ρ => Ty.ofBool (!Ty.toBool (ExprAt.eval e ρ))
  | .neg e, ρ => @Neg.neg Int _ (ExprAt.eval e ρ)
  | .prim p args h pl, _ => p.den pl args h
  | .close site env hΓ hF ht body, ρ => show Fun _ from ⟨⟨_, ⟨site, G, D, hΓ, hF, body⟩, Ty.down _ hΓ (ExprsAt.eval env ρ)⟩, ht⟩
  | .closeRequest site env hΓ hF hps hr body, ρ =>
    show RequestFun _ _ from ⟨⟨_, ⟨site, G, D, hΓ, hF, body⟩, Ty.down _ hΓ (ExprsAt.eval env ρ)⟩, hps, hr⟩
def ExprsAt.eval {Γ : List Ty} {ts : List Ty} : Exprs G Γ ts → Ty.dens Γ → Ty.dens ts
  | .nil, _ => ()
  | .cons e es, ρ => (ExprAt.eval e ρ, ExprsAt.eval es ρ)
def ItemsAt.eval {Γ : List Ty} {t : Ty} : Items G Γ t → Ty.dens Γ → List t.den
  | .nil, _ => []
  | .cons e es, ρ => ExprAt.eval e ρ :: ItemsAt.eval es ρ
def PatchAt.eval {Γ : List Ty} {ts : List Ty} : Patch G Γ ts → Ty.dens Γ → Ty.dens ts → Ty.dens ts
  | .nil, _, () => ()
  | .keep rest, ρ, (x, xs) => (x, PatchAt.eval rest ρ xs)
  | .set e rest, ρ, (_, xs) => (ExprAt.eval e ρ, PatchAt.eval rest ρ xs)
/-- The first clause whose pattern matches and whose guard holds. `h` says an unguarded clause matches, so the clauses
never run out. -/
def ClausesAt.eval {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses G Γ t r sh ne → Ty.dens Γ → (x : t.den) →
    (∃ s ∈ sh, Shape.Matches t s x) → r.den
  | .nil, _, _, h => False.elim (by simp at h)
  | .cons p body rest, ρ, x, h =>
    match hm : p.match x with
    | some δ => ExprAt.eval body (Dens.append δ ρ)
    | none => ClausesAt.eval rest ρ x (ClausesAt.skip hm h)
  | .guarded p guard body rest, ρ, x, h =>
    match p.match x with
    | some δ =>
      if Ty.toBool (ExprAt.eval guard (Dens.append δ ρ)) then ExprAt.eval body (Dens.append δ ρ)
      else ClausesAt.eval rest ρ x h
    | none => ClausesAt.eval rest ρ x h
end

end

def Defs.eval : {G : List Ty} → Defs G → Ty.dens G
  | [], .nil => ()
  | _ :: _, .snoc defs _ body => let g := defs.eval; (body.eval defs (fun v => v.get g) (), g)

/-- A global's value: its body evaluated under the globals before it, computed where an expression refers to it. -/
def Defs.get : {G : List Ty} → Defs G → {t : Ty} → Var G t → t.den
  | _ :: _, .snoc defs _ body, _, .here => body.eval defs defs.get ()
  | _ :: _, .snoc defs _ _, _, .there v => defs.get v

theorem Defs.get_eq_eval : {G : List Ty} → (D : Defs G) → {t : Ty} → (v : Var G t) → D.get v = v.get D.eval
  | _ :: _, .snoc defs _ body, _, .here => by
    have h : (fun {t} (v : Var _ t) => defs.get v) = fun {t} (v : Var _ t) => v.get defs.eval := by
      funext t v; exact Defs.get_eq_eval defs v
    show body.eval defs (fun v => defs.get v) () = body.eval defs (fun v => v.get defs.eval) ()
    rw [h]
  | _ :: _, .snoc defs _ _, _, .there v => Defs.get_eq_eval defs v

def Closure.eval {t : Ty} (f : Closure t) : t.den :=
  f.source.body.eval f.source.defs f.source.defs.get (Ty.up _ f.source.hΓ f.env)

def Fun.fn {t : Ty} (f : Fun t) : t.den0 := Ty.down t f.ht f.eval

def RequestFun.apply {ps : List Ty} {r : Ty} (f : RequestFun ps r) (xs : (Ty.tuple ps).den0) : r.den :=
  f.eval (Ty.up _ f.hps xs)

def MachineV.entryAt {d e : Ty} (m : MachineV d e) (key : m.key.den0) (st : m.state.den0) (data : d.den0)
    (now : Int) : List (RequestV e) :=
  m.entry.apply (.inl (data, key, st, now, ()), ())

def ReactionV.requestsAt {d e : Ty} (x : ReactionV d e) (ev : e.den0) (data : d.den0) (now : Int) : List (RequestV e) :=
  x.react.apply (.inl (data, now, ()), ev, ())

/-- Whether a query's `ensures` holds at the payload `x` and the response `y`; a command's responses always keep it. -/
def ensuresHolds {i a : Ty} : Option (Fun (Ty.fn [i, a] .bool)) → i.den0 → a.den0 → Bool
  | some f, x, y => Ty.toBool (f.fn (x, y, ()))
  | none, _, _ => true

def ExternalRequestV.holds {e : Ty} (r : ExternalRequestV e) (response : (responseTy r.result r.rejection).den0) : Bool :=
  ensuresHolds r.ensures.get? r.value response

/-- Each rule's name and whether it holds of `x`, in the order the spec lists them. -/
def rulesAt {t : Ty} (rs : List (RuleV t)) (x : t.den0) : Ty.rules.den0 :=
  rs.map fun r => (r.name, r.holds.fn (x, ()), ())

/-- The names of the rules that do not hold, in the order the spec lists them. -/
def Step.broken (xs : Ty.rules.den0) : List String :=
  xs.filterMap fun (n, b, ()) => if Ty.toBool b then none else some (n : Str).1

def Program.eval {rootTy : Ty} (p : Program rootTy) : rootTy.den := p.defs.get p.root

theorem Var.get_liftPre {G0 G : List Ty} {t : Ty} {d0 : Defs G0} {d : Defs G} (p : Defs.Prefix d0 d)
    (x : Var G0 t) : d.get (x.liftPre p) = d0.get x := by
  induction p with
  | refl => rfl
  | snoc p _ _ ih => exact ih

end Tazuna.Ir
