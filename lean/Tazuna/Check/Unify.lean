import Tazuna.Check.Type

/-! Finding types: what must hold for two types to be one. Nothing rests on this being right: a term
is checked against its type when it is written, so a wrong answer here is a fault that is reported,
never a verdict. -/

namespace Tazuna.Check

/-- What is known of the holes: `is` has for each what it is, which is itself while it is `open_`. No
hole that is known stands within what another one is. -/
structure Holes where
  open_ : List Nat := []
  is : Array MTy := #[]
  deriving Inhabited

namespace Holes

def fresh (h : Holes) : MTy × Holes := 
  (.hole h.is.size, { open_ := h.is.size :: h.open_, is := h.is.push (.hole h.is.size) })

def resolve (h : Holes) (t : MTy) : MTy := t.map (fun n => (h.is[n]?).elim (.hole n) id) .var

/-- `n` is `t`. -/
private def fill (h : Holes) (n : Nat) (t : MTy) : Holes :=
  let put := MTy.map (fun m => if m == n then t else .hole m) .var
  { h with open_ := h.open_.erase n, is := h.is.map put }

private def weight : List (MTy × MTy) → Nat
  | [] => 0
  | (a, b) :: rest => a.size + b.size + weight rest

private theorem weight_zip : ∀ (xs ys : List MTy) (rest : List (MTy × MTy)),
    weight (xs.zip ys ++ rest) ≤ MTy.sizeAll xs + MTy.sizeAll ys + weight rest
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | x :: xs, y :: ys, rest => by
      have := weight_zip xs ys rest
      simp only [List.zip_cons_cons, List.cons_append, weight, MTy.sizeAll]
      omega

/-- With the equations solved, or `none` where they cannot be. -/
private def solve (h : Holes) (eqs : List (MTy × MTy)) : Option Holes :=
  match eqs with
  | [] => some h
  | (a, b) :: rest =>
    let fillIn (n : Nat) (t : MTy) (go : (h' : Holes) → h'.open_.length < h.open_.length → Option Holes) :
        Option Holes :=
      if t.open_.contains (.hole n) then none
      else if hn : n ∈ h.open_ then
        go (h.fill n t) (by
          have := List.length_erase_of_mem hn
          have := List.length_pos_of_mem hn
          simp only [fill]; omega)
      else none
    match a, b with
    | .hole n, t =>
      if t == .hole n then solve h rest
      else fillIn n t fun h' _ => solve h' (rest.map fun e => (h'.resolve e.1, h'.resolve e.2))
    | t, .hole n => fillIn n t fun h' _ => solve h' (rest.map fun e => (h'.resolve e.1, h'.resolve e.2))
    | .var x, .var y => if x == y then solve h rest else none
    | .con m xs, .con n ys => if m == n && xs.length == ys.length then solve h (xs.zip ys ++ rest) else none
    | .fn xs x, .fn ys y => if xs.length == ys.length then solve h (xs.zip ys ++ (x, y) :: rest) else none
    | _, _ => none
termination_by (h.open_.length, weight eqs)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.right _ (by simp only [weight, MTy.size]; omega)
  · exact Prod.Lex.left _ _ (by assumption)
  · exact Prod.Lex.left _ _ (by assumption)
  · exact Prod.Lex.right _ (by simp only [weight, MTy.size]; omega)
  · refine Prod.Lex.right _ ?_
    have := weight_zip xs ys rest
    simp only [weight, MTy.size]; omega
  · refine Prod.Lex.right _ ?_
    have := weight_zip xs ys ((x, y) :: rest)
    simp only [weight, MTy.size] at this ⊢; omega

def unify (h : Holes) (a b : MTy) : Option Holes := h.solve [(h.resolve a, h.resolve b)]

end Holes

#guard
  let h := ({} : Holes).fresh.2.fresh.2
  (h.unify (.fn [.hole 0, .list (.hole 0)] (.hole 1)) (.fn [.int, .hole 1] (.list .int))).map
    (fun h => h.resolve (.tuple [.hole 0, .hole 1])) == some (.tuple [.int, .list .int])
#guard (({} : Holes).fresh.2.unify (.hole 0) (.list (.hole 0))).isNone

end Tazuna.Check
