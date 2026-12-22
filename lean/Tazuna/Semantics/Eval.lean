import Tazuna.Semantics.Builtin
import Tazuna.Ir.Program
import Tazuna.Semantics.Match

namespace Tazuna.Ir

variable {T : TypeTable}

def intLt (a b : Int) : Bool := decide (a < b)
def intLe (a b : Int) : Bool := decide (a ≤ b)

def BinOp.eval {a b c : Ty} : BinOp T a b c → a.den T → b.den T → c.den T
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
  | @BinOp.eq _ t _, x, y => Ty.ofBool (Ty.eqV T t x y)
  | @BinOp.ne _ t _, x, y => Ty.ofBool (!Ty.eqV T t x y)

/-- `==` evaluates to the meaning's equality (`Ty.eqV_eq`). -/
theorem BinOp.eval_eq {t : Ty} (h : t.comparable T = true) (x y : t.den T) :
    (BinOp.eq h).eval x y = Ty.ofBool (Ty.deq T t x y) := by
  simp only [BinOp.eval, Ty.eqV_eq]

theorem BinOp.eval_ne {t : Ty} (h : t.comparable T = true) (x y : t.den T) :
    (BinOp.ne h).eval x y = Ty.ofBool (!Ty.deq T t x y) := by
  simp only [BinOp.eval, Ty.eqV_eq]

theorem ClausesAt.skip {t : Ty} {Δ : List Ty} {sh : List Shape} {p : Pat T t Δ} {x : t.den T} (hm : p.match x = none)
    (h : ∃ s ∈ p.shape :: sh, Shape.Matches t s x) : ∃ s ∈ sh, Shape.Matches t s x := by
  obtain ⟨s, hs, m⟩ := h
  cases hs with
  | head => have := Pat.match_of_matches p x m; simp [hm] at this
  | tail _ hs => exact ⟨s, hs, m⟩

section
variable {G : List Ty} (D : Defs T G) (look : {t : Ty} → Var G t → t.den T)

mutual
def ExprAt.eval {Γ : List Ty} {t : Ty} : Expr T G Γ t → Ty.dens T Γ → t.den T
  | .int n, _ => n
  | .str s, _ => s
  | .bool b, _ => Ty.ofBool b
  | .var v, ρ => v.get ρ
  | .global v, _ => look v
  | .ctor v es _, ρ => Adt.ofAlts (Alts.inj v (ExprsAt.eval es ρ))
  | .field _ k hk e _, ρ =>
    let ⟨v, fs⟩ := Alts.view (Adt.toAlts (ExprAt.eval e ρ))
    Dens.field fs k (hk _ (List.get_mem _ v))
  | .index e k _, ρ => Dens.get (ExprAt.eval e ρ) k
  | .update hfs e p _, ρ =>
    Adt.ofAlts (cast (congrArg (Ty.alts T) hfs).symm
      (Alts.inj ⟨0, by simp⟩ (PatchAt.eval p ρ (Alts.only (cast (congrArg (Ty.alts T) hfs) (Adt.toAlts (ExprAt.eval e ρ)))))))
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
  | .prim p args h pl, _ => p.den T pl args h
  | .close site env hΓ hF ht body, ρ => show Fun T _ from ⟨⟨_, ⟨site, G, D, hΓ, hF, body⟩, Ty.down _ hΓ (ExprsAt.eval env ρ)⟩, ht⟩
  | .closeRequest site env hΓ hF hps hr body, ρ =>
    show RequestFun T _ _ from ⟨⟨_, ⟨site, G, D, hΓ, hF, body⟩, Ty.down _ hΓ (ExprsAt.eval env ρ)⟩, hps, hr⟩
def ExprsAt.eval {Γ : List Ty} {ts : List Ty} : Exprs T G Γ ts → Ty.dens T Γ → Ty.dens T ts
  | .nil, _ => ()
  | .cons e es, ρ => (ExprAt.eval e ρ, ExprsAt.eval es ρ)
def ItemsAt.eval {Γ : List Ty} {t : Ty} : Items T G Γ t → Ty.dens T Γ → List (t.den T)
  | .nil, _ => []
  | .cons e es, ρ => ExprAt.eval e ρ :: ItemsAt.eval es ρ
def PatchAt.eval {Γ : List Ty} {ts : List Ty} : Patch T G Γ ts → Ty.dens T Γ → Ty.dens T ts → Ty.dens T ts
  | .nil, _, () => ()
  | .keep rest, ρ, (x, xs) => (x, PatchAt.eval rest ρ xs)
  | .set e rest, ρ, (_, xs) => (ExprAt.eval e ρ, PatchAt.eval rest ρ xs)
/-- The first clause whose pattern matches and whose guard holds. `h` says an unguarded clause matches, so the clauses
never run out. -/
def ClausesAt.eval {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses T G Γ t r sh ne → Ty.dens T Γ → (x : t.den T) →
    (∃ s ∈ sh, Shape.Matches t s x) → r.den T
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

/-- Values are not stored in `Defs`: a function's value holds a `Site`, which holds `Defs`, so the types would be
cyclic (`Ty.den` → `Fun` → `Site`). A global is a function or a constant, so the cost is that each reference rebuilds
a constant. A constant that refers to earlier constants several times rebuilds each per reference, so a chain of such
constants doubles the time per level. -/
def Defs.get : {G : List Ty} → Defs T G → {t : Ty} → Var G t → t.den T
  | _ :: _, .snoc defs _ body, _, .here => body.eval defs defs.get ()
  | _ :: _, .snoc defs _ _, _, .there v => defs.get v

def Closure.eval {t : Ty} (f : Closure T t) : t.den T :=
  f.source.body.eval f.source.defs f.source.defs.get (Ty.up _ f.source.hΓ f.env)

def Fun.fn {t : Ty} (f : Fun T t) : t.den0 T := Ty.down t f.ht f.eval

/-- A function's meaning at structure-free arguments is its result there. -/
theorem Fun.eval_up {ps : List Ty} {r : Ty} (f : Fun T (.fn ps r)) (hps : (Ty.tuple ps).isStructureFree T = true)
    (hr : r.isStructureFree T = true) (xs : (Ty.tuple ps).den0 T) : f.eval (Ty.up (.tuple ps) hps xs) = Ty.up r hr (f.fn xs) := by
  have := Ty.up_fn (T := T) ps r f.ht hps hr f.fn xs
  rwa [Fun.fn, Ty.up_down] at this

theorem Fun.fn_app {ps : List Ty} {r : Ty} (f : Fun T (.fn ps r)) (hps : (Ty.tuple ps).isStructureFree T = true)
    (hr : r.isStructureFree T = true) (xs : (Ty.tuple ps).den0 T) : f.fn xs = Ty.down r hr (f.eval (Ty.up (.tuple ps) hps xs)) := by
  rw [f.eval_up hps hr, Ty.down_up]

def RequestFun.apply {ps : List Ty} {r : Ty} (f : RequestFun T ps r) (xs : (Ty.tuple ps).den0 T) : r.den T :=
  f.eval (Ty.up _ f.hps xs)

def MachineV.entryAt {d e : Ty} (m : MachineV T d e) (key : m.key.den0 T) (st : m.state.den0 T) (data : d.den0 T)
    (now : Int) : List (RequestV T e) :=
  m.entry.apply (.inl (data, key, st, now, ()), ())

def ReactionV.requestsAt {d e : Ty} (x : ReactionV T d e) (ev : e.den0 T) (data : d.den0 T) (now : Int) : List (RequestV T e) :=
  x.react.apply (.inl (data, now, ()), ev, ())

/-- Whether a query's `ensures` holds at the payload `x` and the response `y`; a command's responses always keep it. -/
def ensuresHolds {i a : Ty} : Option (Fun T (Ty.fn [i, a] .bool)) → i.den0 T → a.den0 T → Bool
  | some f, x, y => Ty.toBool (f.fn (x, y, ()))
  | none, _, _ => true

def ExternalRequestV.holds {e : Ty} (r : ExternalRequestV T e) (response : (responseTy r.result r.rejection).den0 T) : Bool :=
  ensuresHolds r.ensures.get? r.value response

/-- Each rule's name and whether it holds of `x`, in the order the spec lists them. -/
def rulesAt {t : Ty} (rs : List (RuleV T t)) (x : t.den0 T) : Ty.rules.den0 T :=
  rs.map fun r => (r.name, r.holds.fn (x, ()), ())

/-- The names of the rules that do not hold, in the order the spec lists them. -/
def Step.broken (xs : Ty.rules.den0 T) : List String :=
  xs.filterMap fun (n, b, ()) => if Ty.toBool b then none else some (n : Str).1

def Program.eval {rootTy : Ty} (p : Program T rootTy) : rootTy.den T := p.defs.get p.root

theorem Defs.get_liftPre {G0 G : List Ty} {t : Ty} {d0 : Defs T G0} {d : Defs T G} (p : Defs.Prefix d0 d)
    (x : Var G0 t) : d.get (x.liftPre p) = d0.get x := by
  induction p with
  | refl => rfl
  | snoc p _ _ ih => exact ih

end Tazuna.Ir
