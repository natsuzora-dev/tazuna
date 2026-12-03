import Tazuna.Semantics.Builtin
import Tazuna.Semantics.Match

/-! Evaluation of the typed IR. It is total by construction: types are finite trees, globals see only earlier
globals, a function value is a Lean function, and every case carries the proof that some unguarded clause matches
each value. So `eval` needs neither fuel nor a failure value. -/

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
variable {G : List Ty} (D : Defs G) (g : Ty.dens G)

mutual
def ExprAt.eval {Γ : List Ty} {t : Ty} : Expr G Γ t → Ty.dens Γ → t.den
  | .int n, _ => n
  | .str s, _ => s
  | .bool b, _ => Ty.ofBool b
  | .var v, ρ => v.get ρ
  | .global v, _ => v.get g
  | .ctor v es, ρ => Alts.inj v (ExprsAt.eval es ρ)
  | .field _ k hk e, ρ =>
    let ⟨v, fs⟩ := Alts.view (ExprAt.eval e ρ)
    Dens.field fs k (hk _ (List.get_mem _ v))
  | .index e k, ρ => Dens.get (ExprAt.eval e ρ) k
  | .update e p, ρ => Alts.inj ⟨0, by simp⟩ (PatchAt.eval p ρ (Alts.only (ExprAt.eval e ρ)))
  | .call f args, ρ => ExprAt.eval f ρ (ExprsAt.eval args ρ)
  | .lam body, ρ => fun xs => ExprAt.eval body (Dens.append xs ρ)
  | .let_ e body, ρ => ExprAt.eval body (ExprAt.eval e ρ, ρ)
  | .case e cs hc, ρ =>
    let x := ExprAt.eval e ρ
    ClausesAt.eval cs ρ x (hc.sound x)
  | .list items, ρ => ItemsAt.eval items ρ
  | .tuple es, ρ => ExprsAt.eval es ρ
  | .bin op l r, ρ => op.eval (ExprAt.eval l ρ) (ExprAt.eval r ρ)
  | .not e, ρ => Ty.ofBool (!Ty.toBool (ExprAt.eval e ρ))
  | .neg e, ρ => @Neg.neg Int _ (ExprAt.eval e ρ)
  | .prim p args h, _ => p.den args h
  | .close site env hΓ hF ht body, ρ => show Fun _ from ⟨⟨_, ⟨site, G, D, hΓ, hF, body⟩, Ty.down _ hΓ (ExprsAt.eval env ρ)⟩, ht⟩
  | .closeEffect site env hΓ hF hps hr body, ρ =>
    show EffectFun _ _ from ⟨⟨_, ⟨site, G, D, hΓ, hF, body⟩, Ty.down _ hΓ (ExprsAt.eval env ρ)⟩, hps, hr⟩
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

/-- Every global's value, each computed from the ones before it. -/
def Defs.eval : {G : List Ty} → Defs G → Ty.dens G
  | [], .nil => ()
  | _ :: _, .snoc defs _ body => let g := defs.eval; (body.eval defs g (), g)

/-- What a closure record means: its source's value over its definitions, at the values it captured. -/
def Closure.eval {t : Ty} (f : Closure t) : t.den :=
  f.source.body.eval f.source.defs f.source.defs.eval (Ty.up _ f.source.hΓ f.env)

/-- A kept function as the step applies it. -/
def Fun.fn {t : Ty} (f : Fun t) : t.den0 := Ty.down t f.ht f.eval

/-- What a kept function that returns effects means at the arguments `xs`: its source's value. -/
def EffectFun.apply {ps : List Ty} {r : Ty} (f : EffectFun ps r) (xs : (Ty.tuple ps).den0) : r.den :=
  f.eval (Ty.up _ f.hps xs)

/-- The effects an instance of the machine starts on entering `st`. -/
def MachineV.effectAt {r e : Ty} (m : MachineV r e) (key : m.key.den0) (st : m.state.den0) (records : r.den0)
    (now : Int) : List (EffectV e) :=
  m.effect.apply (.inl (records, key, st, now, ()), ())

/-- The effects the reaction starts for the event `ev`. -/
def ReactionV.effectsAt {r e : Ty} (x : ReactionV r e) (ev : e.den0) (records : r.den0) (now : Int) : List (EffectV e) :=
  x.react.apply (.inl (records, now, ()), ev, ())

/-- The rules a query's `ensures` keeps at the input `x` and the answer `y`; a command's answers keep none. -/
def ensuresRules {i a : Ty} : Option (Fun (Ty.fn [i, a] Ty.rules)) → i.den0 → a.den0 → Ty.rules.den0
  | some f, x, y => f.fn (x, y, ())
  | none, _, _ => []

/-- The rules an answer to the request keeps: its query's `ensures` at the request's input. -/
def RequestV.holds {e : Ty} (r : RequestV e) (answer : (answerTy r.output r.rejection).den0) : Ty.rules.den0 :=
  ensuresRules r.ensures.get? r.value answer

def Program.eval {rootTy : Ty} (p : Program rootTy) : rootTy.den := p.root.get p.defs.eval

/-- Definitions that extend `d0` give each of its globals the value `d0` gives it. -/
theorem Var.get_liftPre {G0 G : List Ty} {t : Ty} {d0 : Defs G0} {d : Defs G} (p : Defs.Prefix d0 d)
    (x : Var G0 t) : (x.liftPre p).get d.eval = x.get d0.eval := by
  induction p with
  | refl => rfl
  | snoc p _ _ ih => exact ih

end Tazuna.Ir
