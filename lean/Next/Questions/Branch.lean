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

/-- The numbers of the leaves that something is asked about. -/
def leavesWhere (f : {ctx : List Ty} → leaf ctx → Bool) {ctx : List Ty} (t : Tree leaf ctx) : List Nat :=
  ((ofLeaves f t).zipIdx.filter (·.1)).map (·.2)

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

end Tazuna.Questions
