import Tazuna.Core.Value
import Tazuna.Core.Write

/-! A closed function of a spec used inside another term, and what it runs to there. The arguments are
named by `let` in front of the body, so nothing is written twice. -/

namespace Tazuna.Core

/-! ## Renaming keeps what a term means -/

/-- The renamed variables hold what the old ones hold. -/
def Follows {V : Ty → Type} {ctx ctx' : List Ty} (r : Ren ctx ctx') (e : Env V ctx) (e' : Env V ctx') : Prop :=
  ∀ {t : Ty} (v : Var ctx t), Env.lookup (r v) e' = Env.lookup v e

section

variable {V : Ty → Type} {ctx ctx' : List Ty} {r : Ren ctx ctx'} {e : Env V ctx} {e' : Env V ctx'}

theorem Follows.lift (h : Follows r e e') {u : Ty} (x : V u) :
    Follows (Ren.lift r (u := u)) (ctx := u :: ctx) (x, e) (x, e') := fun v => by
  cases v with
  | here => rfl
  | there v => exact h v

theorem Follows.lifts (h : Follows r e e') : ∀ {bs : List Ty} (x : Env V bs),
    Follows (Ren.lifts bs r) (Env.append x e) (Env.append x e')
  | [], _ => h
  | _ :: _, x => fun v => match v with
    | .here => rfl
    | .there v => Follows.lifts h x.2 v

theorem Follows.there (e : Env V ctx) {u : Ty} (x : V u) :
    Follows (ctx' := u :: ctx) (fun v => .there v) e (x, e) := fun _ => rfl

end

mutual

theorem eval_ren {V : Ty → Type} [Domain V] : ∀ {ctx ctx' : List Ty} {t : Ty} {r : Ren ctx ctx'} {p : Domain.Place V} {e : Env V ctx}
    {e' : Env V ctx'} (x : Term ctx t), Follows r e e' →
    eval (V := V) (x.ren r) p e' = eval (V := V) x p e
  | _, _, _, _, _, _, _, .var v, h => h v
  | _, _, _, _, _, _, _, .int _, _ => rfl
  | _, _, _, _, _, _, _, .bool _, _ => rfl
  | _, _, _, _, _, _, _, .str _, _ => rfl
  | _, _, _, _, _, _, _, .bi b args fs, h => by
      simp only [Term.ren, eval, args_ren args h, lams_ren fs h]
  | _, _, _, _, _, _, _, .con k _ args, h => by simp only [Term.ren, eval, args_ren args h]
  | _, _, _, _, _, _, _, .case scr bs, h => by
      simp only [Term.ren, eval, eval_ren scr h]
      congr 1
      funext k fs hk xs
      exact arm_ren bs h k hk xs
  | _, _, _, _, _, _, _, .ite c a b, h => by
      simp only [Term.ren, eval, eval_ren c h, eval_ren a h, eval_ren b h]
  | _, _, _, _, _, _, _, .let_ x b, h => by
      simp only [Term.ren, eval, eval_ren x h]
      exact eval_ren b (h.lift _)

theorem args_ren {V : Ty → Type} [Domain V] : ∀ {ctx ctx' ts : List Ty} {r : Ren ctx ctx'} {p : Domain.Place V} {e : Env V ctx} {e' : Env V ctx'}
    (xs : Terms ctx ts), Follows r e e' →
    evalArgs (V := V) (xs.ren r) p e' = evalArgs (V := V) xs p e
  | _, _, _, _, _, _, _, .nil, _ => rfl
  | _, _, _, _, _, _, _, .cons x xs, h => by
      simp only [Terms.ren, evalArgs, eval_ren x h, args_ren xs h]; rfl

theorem arm_ren {V : Ty → Type} [Domain V] : ∀ {ctx ctx' : List Ty} {cs : Ctors} {t : Ty} {r : Ren ctx ctx'} {p : Domain.Place V} {e : Env V ctx}
    {e' : Env V ctx'} (bs : Branches ctx cs t), Follows r e e' → ∀ (k : Nat) {fs : Fields}
    (hk : cs.at? k = some fs) (xs : Env V fs.tys),
    evalArm (V := V) (bs.ren r) p e' k hk xs = evalArm (V := V) bs p e k hk xs
  | _, _, _, _, _, _, _, _, .cons b _, h, 0, _, rfl, xs => by
      simp only [Branches.ren, evalArm, Env.appendFields_eq]
      exact eval_ren b (h.lifts xs)
  | _, _, _, _, _, _, _, _, .cons _ bs, h, k + 1, _, hk, xs => arm_ren bs h k hk xs

theorem lams_ren {V : Ty → Type} [Domain V] : ∀ {ctx ctx' : List Ty} {as : List Arg} {r : Ren ctx ctx'} {e : Env V ctx}
    {e' : Env V ctx'} (fs : Lams ctx as), Follows r e e' →
    evalLams (V := V) (fs.ren r) e' = evalLams (V := V) fs e
  | _, _, _, _, _, _, .nil, _ => rfl
  | _, _, _, _, _, _, .cons f fs, h => by
      simp only [Lams.ren, evalLams, lams_ren fs h]
      congr 1
      funext p xs
      exact eval_ren f (h.lifts xs)

end

theorem run_ren {ctx ctx' : List Ty} {t : Ty} {r : Ren ctx ctx'} {e : Env Run ctx} {e' : Env Run ctx'}
    (h : Follows r e e') (x : Term ctx t) : run (x.ren r) e' = run x e := eval_ren x h

theorem run_wk {ctx : List Ty} {t u : Ty} {e : Env Run ctx} {y : Val} {x : Term ctx t} :
    run (x.wk (u := u)) (y, e) = run x e := run_ren (Follows.there e y) x

/-! ## Giving arguments -/

/-- Past the variables in front. -/
def Ren.skip {ctx : List Ty} : (us : List Ty) → Ren ctx (us ++ ctx)
  | [] => fun v => v
  | _ :: us => fun v => .there (Ren.skip us v)

/-- What stands in front, where more follows. -/
def Ren.front {ctx : List Ty} : {us : List Ty} → Ren us (us ++ ctx)
  | _ :: _, _, .here => .here
  | _ :: _, _, .there v => .there (Ren.front v)

theorem follows_skip {ctx : List Ty} {e : Env Run ctx} : ∀ {us : List Ty} (x : Env Run us),
    Follows (Ren.skip us) e (Env.append x e)
  | [], _, _, _ => rfl
  | _ :: _, x, _, v => follows_skip x.2 v

theorem follows_front {ctx : List Ty} {e : Env Run ctx} : ∀ {us : List Ty} (x : Env Run us),
    Follows Ren.front x (Env.append x e)
  | _ :: _, _, _, .here => rfl
  | _ :: _, x, _, .there v => follows_front x.2 v

/-- The body with these arguments for its first variables. -/
def Term.give {ctx : List Ty} {t : Ty} : {us : List Ty} → Terms ctx us → Term (us ++ ctx) t → Term ctx t
  | [], _, b => b
  | _ :: us, .cons x xs, b => Term.give xs (.let_ (x.ren (Ren.skip us)) b)

/-- A function that the spec gives by itself, used at these arguments. -/
def Term.app {ctx takes : List Ty} {t : Ty} (f : Term takes t) (xs : Terms ctx takes) : Term ctx t :=
  Term.give xs (f.ren Ren.front)

theorem run_give {ctx : List Ty} {t : Ty} {e : Env Run ctx} : ∀ {us : List Ty} (xs : Terms ctx us)
    (b : Term (us ++ ctx) t), run (Term.give xs b) e = run b (Env.append (evalArgs xs () e) e)
  | [], .nil, _ => rfl
  | _ :: us, .cons x xs, b => by
      refine (run_give xs _).trans ?_
      change run b (run (x.ren (Ren.skip us)) (Env.append (evalArgs xs () e) e), _) = _
      rw [run_ren (follows_skip _)]
      rfl

theorem run_app {ctx takes : List Ty} {t : Ty} {f : Term takes t} {xs : Terms ctx takes}
    {e : Env Run ctx} : run (f.app xs) e = run f (evalArgs xs () e) :=
  (run_give xs _).trans (run_ren (follows_front _) f)

/-! ## Labels -/

mutual

/-- The labels that a term makes new ids under. -/
def Term.labels : {ctx : List Ty} → {t : Ty} → Term ctx t → List Gleam.Str
  | _, _, .bi b args fs => (match b with | .newId l => [l] | _ => []) ++ Terms.labels args ++ Lams.labels fs
  | _, _, .con _ _ args => Terms.labels args
  | _, _, .case x bs => Term.labels x ++ Branches.labels bs
  | _, _, .ite c a b => Term.labels c ++ Term.labels a ++ Term.labels b
  | _, _, .let_ x b => Term.labels x ++ Term.labels b
  | _, _, _ => []

def Terms.labels : {ctx ts : List Ty} → Terms ctx ts → List Gleam.Str
  | _, _, .nil => []
  | _, _, .cons x xs => Term.labels x ++ Terms.labels xs

def Branches.labels : {ctx : List Ty} → {cs : Ctors} → {t : Ty} → Branches ctx cs t → List Gleam.Str
  | _, _, _, .nil => []
  | _, _, _, .cons b bs => Term.labels b ++ Branches.labels bs

def Lams.labels : {ctx : List Ty} → {as : List Arg} → Lams ctx as → List Gleam.Str
  | _, _, .nil => []
  | _, _, .cons f fs => Term.labels f ++ Lams.labels fs

end

end Tazuna.Core
