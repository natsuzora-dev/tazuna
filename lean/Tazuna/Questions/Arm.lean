import Tazuna.Meaning

/-! A function of an event is most often one `case` on it, with an arm for each event there is. Where it is known which
event it is given, only that arm says anything. The others are left out, so that a question about one event does not
hold what is said of them all. -/

namespace Tazuna.Core

/-- Whether these are one variable. -/
def Var.same : {ctx : List Ty} → {t u : Ty} → Var ctx t → Var ctx u → Bool
  | _, _, _, .here, .here => true
  | _, _, _, .there v, .there w => v.same w
  | _, _, _, _, _ => false

/-- The argument that a variable stands for. -/
def Terms.get : {ctx takes : List Ty} → {t : Ty} → Terms ctx takes → Var takes t → Term ctx t
  | _, _, _, .cons x _, .here => x
  | _, _, _, .cons _ xs, .there v => xs.get v

/-- The arms that are picked by their number, and `other` for the rest. -/
def Branches.only : {ctx : List Ty} → {cs : Ctors} → {t : Ty} → Branches ctx cs t → (Nat → Bool) → Term ctx t →
    Branches ctx cs t
  | _, _, _, .nil, _, _ => .nil
  | _, _, _, .cons (fs := fs) b bs, pick, other =>
      .cons (if pick 0 then b else other.ren (Ren.skip fs.tys)) (bs.only (fun k => pick (k + 1)) other)

/-- The function where this variable is a value of the constructor `k`. -/
def Term.arm {takes : List Ty} {t u : Ty} (f : Term takes t) (i : Var takes u) (k : Nat) (other : Term takes t) :
    Term takes t := match f with
  | .case (.var v) bs => if v.same i then .case (.var v) (bs.only (· == k) other) else .case (.var v) bs
  | f => f

/-- Which constructor makes the value, where the text shows it. -/
def Term.made {ctx : List Ty} {t : Ty} : Term ctx t → Option Nat
  | .con k _ _ => some k
  | _ => none

/-- The function at these arguments: `f.app xs`, without what it does not come to at the argument `i`. -/
def Term.appAt {ctx takes : List Ty} {t u : Ty} (f : Term takes t) (xs : Terms ctx takes) (i : Var takes u)
    (other : Term takes t) : Term ctx t := match (xs.get i).made with
  | some k => (f.arm i k other).app xs
  | none => f.app xs

/-! ## It is the same function there -/

private theorem same_lookup : ∀ {ctx : List Ty} {t u : Ty} {v : Var ctx t} {w : Var ctx u} (e : Env Run ctx),
    v.same w = true → (Env.lookup v e : Val) = Env.lookup w e
  | _, _, _, .here, .here, _, _ => rfl
  | _, _, _, .there _, .there _, e, h => same_lookup e.2 h
  | _, _, _, .here, .there _, _, h => nomatch h
  | _, _, _, .there _, .here, _, h => nomatch h

private theorem run_get : ∀ {ctx takes : List Ty} {t : Ty} (xs : Terms ctx takes) (v : Var takes t) (e : Env Run ctx),
    Env.lookup v (evalArgs (V := Run) xs () e) = run (xs.get v) e
  | _, _, _, .cons _ _, .here, _ => rfl
  | _, _, _, .cons _ xs, .there v, e => run_get xs v e

private theorem only_arm {ctx : List Ty} {t : Ty} {e : Env Run ctx} {other : Term ctx t} : ∀ {cs : Ctors} (bs : Branches ctx cs t) {pick : Nat → Bool}
    (k : Nat) {fs : Fields} (hk : cs.at? k = some fs) (xs : Env Run fs.tys), pick k = true →
    evalArm (V := Run) (bs.only pick other) () e k hk xs = evalArm (V := Run) bs () e k hk xs
  | _, .cons b _, _, 0, _, rfl, xs, h => by simp only [Branches.only, evalArm, h, ↓reduceIte]
  | _, .cons _ bs, _, k + 1, _, hk, xs, h => only_arm bs k hk xs h

private theorem run_arm {takes : List Ty} {t u : Ty} {f other : Term takes t} {i : Var takes u} {k : Nat} {xs : List Val}
    {e : Env Run takes} (h : Env.lookup i e = Val.con k xs) : run (f.arm i k other) e = run f e := by
  unfold Term.arm
  split
  · rename_i v bs
    split
    · rename_i hv
      have hv : Env.lookup v e = Val.con k xs := (same_lookup e hv).trans h
      change Domain.case (V := Run) (Env.lookup v e) _ = Domain.case (V := Run) (Env.lookup v e) _
      rw [hv]
      unfold Domain.case instDomainRun
      dsimp only
      split
      · exact only_arm bs k _ _ (by simp)
      · rfl
    · rfl
  · rfl

theorem run_appAt {ctx takes : List Ty} {t u : Ty} {f other : Term takes t} {xs : Terms ctx takes} {i : Var takes u}
    {e : Env Run ctx} : run (f.appAt xs i other) e = run f (evalArgs xs () e) := by
  unfold Term.appAt
  split
  · rename_i k hk
    refine run_app.trans ?_
    have : ∃ vs, run (xs.get i) e = Val.con k vs := by
      revert hk
      generalize xs.get i = x
      cases x <;> intro hk <;> cases hk
      exact ⟨_, rfl⟩
    have ⟨vs, hvs⟩ := this
    exact run_arm ((run_get xs i e).trans hvs)
  · exact run_app

end Tazuna.Core
