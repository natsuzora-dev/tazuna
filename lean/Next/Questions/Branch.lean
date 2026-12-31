import Next.Meaning

/-! One question for each leaf of what an input answers. The tree stays as it is written, with the
goal at the one leaf that is asked about and `True` at the others, so nothing has to be said of how the
leaf is reached. -/

namespace Tazuna.Questions

open Tazuna.Core

/-- What stands at the leaves of a tree, moved to where its variables have other places. -/
abbrev Moves (leaf : List Ty → Type) : Type := {ctx ctx' : List Ty} → Ren ctx ctx' → leaf ctx → leaf ctx'

/-- What is asked of a leaf, wherever it stands. The variables of the question are renamed to it. -/
abbrev Asks (us : List Ty) (leaf : List Ty → Type) : Type :=
  {ctx : List Ty} → Ren us ctx → leaf ctx → Term ctx .bool

variable {leaf : List Ty → Type}

mutual

def leaves : {ctx : List Ty} → Tree leaf ctx → Nat
  | _, .leaf _ => 1
  | _, .case _ arms => armLeaves arms
  | _, .ite _ a b => leaves a + leaves b
  | _, .let_ _ b => leaves b

def armLeaves : {ctx : List Ty} → {cs : Ctors} → TreeArms leaf ctx cs → Nat
  | _, _, .nil => 0
  | _, _, .cons a as => leaves a + armLeaves as

end

section

variable {β : Type} (f : {ctx : List Ty} → leaf ctx → β)

mutual

/-- What is said of each leaf, in the order of their numbers. -/
def ofLeaves : {ctx : List Ty} → Tree leaf ctx → List β
  | _, .leaf x => [f x]
  | _, .case _ arms => ofArms arms
  | _, .ite _ a b => ofLeaves a ++ ofLeaves b
  | _, .let_ _ b => ofLeaves b

def ofArms : {ctx : List Ty} → {cs : Ctors} → TreeArms leaf ctx cs → List β
  | _, _, .nil => []
  | _, _, .cons a as => ofLeaves a ++ ofArms as

end

mutual

theorem length_ofLeaves : ∀ {ctx : List Ty} (t : Tree leaf ctx), (ofLeaves f t).length = leaves t
  | _, .leaf _ => rfl
  | _, .case _ arms => length_ofArms arms
  | _, .ite _ a b => by simp [ofLeaves, leaves, length_ofLeaves a, length_ofLeaves b]
  | _, .let_ _ b => length_ofLeaves b

theorem length_ofArms : ∀ {ctx : List Ty} {cs : Ctors} (as : TreeArms leaf ctx cs), (ofArms f as).length = armLeaves as
  | _, _, .nil => rfl
  | _, _, .cons a as => by simp [ofArms, armLeaves, length_ofLeaves a, length_ofArms as]

end

/-- The numbers of the leaves that something is asked about. -/
def leavesWhere (f : {ctx : List Ty} → leaf ctx → Bool) {ctx : List Ty} (t : Tree leaf ctx) : List Nat :=
  ((ofLeaves f t).zipIdx.filter (·.1)).map (·.2)

theorem mem_leavesWhere {f : {ctx : List Ty} → leaf ctx → Bool} {ctx : List Ty} {t : Tree leaf ctx} {n : Nat}
    (h : (ofLeaves f t)[n]? = some true) : n ∈ leavesWhere f t :=
  List.mem_map.2 ⟨(true, n), List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 h, rfl⟩, rfl⟩

private theorem before_app {β : Type} {a b : List β} {n : Nat} {y : β} (h : a[n]? = some y) : (a ++ b)[n]? = some y := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]

private theorem after_app {β : Type} {a b : List β} {n k : Nat} {y : β} (hk : a.length = k) (h : b[n]? = some y) :
    (a ++ b)[n + k]? = some y := by
  rw [List.getElem?_append_right (by omega), show n + k - a.length = n by omega, h]

end

variable {us : List Ty} (moves : Moves leaf) (asks : Asks us leaf)

mutual

/-- The tree in a question, with the goal at the leaves picked by their number. -/
def atLeaf : {ctx ctx' : List Ty} → Tree leaf ctx → Ren ctx ctx' → Ren us ctx' → (Nat → Bool) → Term ctx' .bool
  | _, _, .leaf x, r, q, pick => if pick 0 then asks q (moves r x) else .bool true
  | _, _, .case x arms, r, q, pick => .case (x.ren r) (atArm arms r q pick)
  | _, _, .ite c a b, r, q, pick =>
      .ite (c.ren r) (atLeaf a r q pick) (atLeaf b r q fun n => pick (n + leaves a))
  | _, _, .let_ x b, r, q, pick => .let_ (x.ren r) (atLeaf b (Ren.lift r) (fun v => .there (q v)) pick)

def atArm : {ctx ctx' : List Ty} → {cs : Ctors} → TreeArms leaf ctx cs → Ren ctx ctx' → Ren us ctx' →
    (Nat → Bool) → Branches ctx' cs .bool
  | _, _, _, .nil, _, _, _ => .nil
  | _, _, _, .cons (fs := fs) a as, r, q, pick =>
      .cons (atLeaf a (Ren.lifts fs.tys r) (fun v => Ren.skip fs.tys (q v)) pick)
        (atArm as r q fun n => pick (n + leaves a))

end

/-! ## What it runs to -/

/-- The leaf that a run comes to: its number, itself, and its variables. -/
structure Came (us : List Ty) {ctx ctx' : List Ty} (tree : Tree leaf ctx) (r : Ren ctx ctx') (q : Ren us ctx')
    (u : Env Run us) (e : Env Run ctx) (e' : Env Run ctx') where
  number : Nat
  lt : number < leaves tree
  {c c' : List Ty}
  x : leaf c
  r' : Ren c c'
  q' : Ren us c'
  env : Env Run c
  env' : Env Run c'
  has : EnvHas env
  has' : EnvHas env'
  follows : Follows r' env env'
  sees : Follows q' u env'
  /-- it is the leaf of that number -/
  stands {β : Type} (f : {ctx : List Ty} → leaf ctx → β) : (ofLeaves f tree)[number]? = some (f x)
  /-- the tree runs to it -/
  term {t : Ty} (f : {ctx : List Ty} → leaf ctx → Term ctx t) : run (tree.term f) e = run (f x) env
  /-- and the question to what is asked of it, where it is asked about -/
  goal (asks : Asks us leaf) (pick : Nat → Bool) : run (atLeaf moves asks tree r q pick) e' =
    if pick number then run (asks q' (moves r' x)) env' else .b true

/-- The same for the arm of a constructor. -/
structure CameArm (us : List Ty) {ctx ctx' : List Ty} {cs : Ctors} (arms : TreeArms leaf ctx cs)
    (r : Ren ctx ctx') (q : Ren us ctx') (u : Env Run us) (e : Env Run ctx) (e' : Env Run ctx') (k : Nat)
    {fs : Fields} (hk : cs.at? k = some fs) (xs : Env Run fs.tys) where
  number : Nat
  lt : number < armLeaves arms
  {c c' : List Ty}
  x : leaf c
  r' : Ren c c'
  q' : Ren us c'
  env : Env Run c
  env' : Env Run c'
  has : EnvHas env
  has' : EnvHas env'
  follows : Follows r' env env'
  sees : Follows q' u env'
  stands {β : Type} (f : {ctx : List Ty} → leaf ctx → β) : (ofArms f arms)[number]? = some (f x)
  term {t : Ty} (f : {ctx : List Ty} → leaf ctx → Term ctx t) :
    evalArm (V := Run) (TreeArms.term f arms) () e k hk xs = run (f x) env
  goal (asks : Asks us leaf) (pick : Nat → Bool) :
    evalArm (V := Run) (atArm moves asks arms r q pick) () e' k hk xs =
      if pick number then run (asks q' (moves r' x)) env' else .b true

mutual

/-- Every run comes to one leaf. -/
theorem came : ∀ {ctx ctx' : List Ty} (tree : Tree leaf ctx) {r : Ren ctx ctx'} {q : Ren us ctx'}
    {u : Env Run us} {e : Env Run ctx} {e' : Env Run ctx'}, EnvHas e → EnvHas e' →
    Follows r e e' → Follows q u e' → Nonempty (Came moves us tree r q u e e')
  | _, _, .leaf x, r, q, _, e, e', he, he', hr, hq =>
      ⟨{ number := 0, lt := by simp [leaves], x, r' := r, q' := q, env := e, env' := e', has := he, has' := he'
         follows := hr, sees := hq, stands := fun _ => rfl, term := fun _ => rfl
         goal := fun _ pick => (by
           show run (if pick 0 then _ else _) _ = _
           split; rfl; rfl) }⟩
  | _, _, .case (cs := cs) x arms, r, q, _, e, e', he, he', hr, hq => by
      obtain ⟨k, xs, hv, hf⟩ := has_data (run_has x he)
      obtain ⟨fs, hk⟩ := at?_of_lt (hasCtors_lt hf)
      have hxs := has_fill ((hasCtors_at hk).1 hf)
      obtain ⟨c⟩ := cameArm arms he he' hr hq k hk (Run.fill fs xs) hxs
      refine ⟨{ number := c.number, lt := c.lt, x := c.x, r' := c.r', q' := c.q', env := c.env, env' := c.env'
                has := c.has, has' := c.has', follows := c.follows, sees := c.sees
                stands := fun f => c.stands f, term := fun f => ?_, goal := fun asks pick => ?_ }⟩
      · refine Eq.trans ?_ (c.term f)
        show Domain.case (V := Run) (run x e) _ = _
        rw [show run x e = _ from hv, run_case hk]
      · refine Eq.trans ?_ (c.goal asks pick)
        show Domain.case (V := Run) (run (x.ren r) e') _ = _
        rw [show run (x.ren r) e' = _ from (run_ren hr x).trans hv, run_case hk]
  | _, _, .ite p a b, r, q, _, e, e', he, he', hr, hq => by
      have hp : run (p.ren r) e' = run p e := run_ren hr p
      cases h : (run p e).toBool with
      | true =>
        obtain ⟨c⟩ := came a he he' hr hq
        exact ⟨{ c with
          lt := by have := c.lt; simp only [leaves]; omega
          stands := fun f => before_app (c.stands f)
          term := fun f => (by
            show (if (run p e).toBool then _ else _) = _
            rw [h]; exact c.term f)
          goal := fun asks pick => (by
            show (if (run (p.ren r) e').toBool then _ else _) = _
            rw [hp, h]; exact c.goal asks pick) }⟩
      | false =>
        obtain ⟨c⟩ := came b he he' hr hq
        exact ⟨{ c with
          number := c.number + leaves a
          lt := by have := c.lt; simp only [leaves]; omega
          stands := fun f => after_app (length_ofLeaves f a) (c.stands f)
          term := fun f => (by
            show (if (run p e).toBool then _ else _) = _
            rw [h]; exact c.term f)
          goal := fun asks pick => (by
            show (if (run (p.ren r) e').toBool then _ else _) = _
            rw [hp, h]; exact c.goal asks fun n => pick (n + leaves a)) }⟩
  | _, _, .let_ x b, r, q, _, e, e', he, he', hr, hq => by
      have hx : run (x.ren r) e' = run x e := run_ren hr x
      obtain ⟨c⟩ := came b (e := (run x e, e)) (e' := (run x e, e')) ⟨run_has x he, he⟩
        ⟨run_has x he, he'⟩ (Follows.lift hr _)
        (q := fun v => .there (q v)) (fun v => hq v)
      exact ⟨{ c with
        lt := c.lt
        stands := fun f => c.stands f
        term := fun f => c.term f
        goal := fun asks pick => (by
          refine Eq.trans ?_ (c.goal asks pick)
          exact congrArg (fun y => eval (V := Run) (atLeaf moves asks b (Ren.lift r) (fun v => .there (q v)) pick)
            () (y, e')) hx) }⟩

theorem cameArm : ∀ {ctx ctx' : List Ty} {cs : Ctors} (arms : TreeArms leaf ctx cs) {r : Ren ctx ctx'}
    {q : Ren us ctx'} {u : Env Run us} {e : Env Run ctx} {e' : Env Run ctx'}, EnvHas e → EnvHas e' →
    Follows r e e' → Follows q u e' → ∀ (k : Nat) {fs : Fields} (hk : cs.at? k = some fs) (xs : Env Run fs.tys), EnvHas xs →
    Nonempty (CameArm moves us arms r q u e e' k hk xs)
  | _, _, _, .cons (fs := fs) a as, r, q, _, e, e', he, he', hr, hq, 0, _, rfl, xs, hxs => by
      obtain ⟨c⟩ := came a (EnvHas.append hxs he) (EnvHas.append hxs he') (Follows.lifts hr xs)
        (q := fun v => Ren.skip fs.tys (q v)) (fun v => (follows_skip xs _).trans (hq v))
      exact ⟨{ c with
        lt := by have := c.lt; simp only [armLeaves]; omega
        stands := fun f => before_app (c.stands f)
        term := fun f => (by
          simp only [TreeArms.term, evalArm, Env.appendFields_eq]; exact c.term f)
        goal := fun asks pick => (by
          simp only [atArm, evalArm, Env.appendFields_eq]; exact c.goal asks pick) }⟩
  | _, _, _, .cons a as, r, q, _, e, e', he, he', hr, hq, k + 1, _, hk, xs, hxs => by
      obtain ⟨c⟩ := cameArm as he he' hr hq k hk xs hxs
      exact ⟨{ c with
        number := c.number + leaves a
        lt := by have := c.lt; simp only [armLeaves]; omega
        stands := fun f => after_app (length_ofLeaves f a) (c.stands f)
        term := fun f => c.term f
        goal := fun asks pick => c.goal asks fun n => pick (n + leaves a) }⟩

end

end Tazuna.Questions
