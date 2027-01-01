import Tazuna.Meaning

/-! One question for each leaf of what an input answers. The leaves are numbered in the order they are written. -/

namespace Tazuna.Questions

open Tazuna.Core

/-- What stands at the leaves of a tree, moved to where its variables have other places. -/
abbrev Moves (leaf : List Ty → Type) : Type := {ctx ctx' : List Ty} → Ren ctx ctx' → leaf ctx → leaf ctx'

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

end Tazuna.Questions
