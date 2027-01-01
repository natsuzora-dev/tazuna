import Tazuna.Check.Type

/-! What must be known first, for types and for functions: each comes after all that it uses. -/

namespace Tazuna.Check

structure Order where
  /-- each after what it uses, but for the loops -/
  sorted : Array Name := #[]
  /-- each a loop: every one uses the next, and the last the first -/
  loops : List (List Name) := []

/-- `waiting` are not looked at yet, `opened` are, and wait for what they use. The path is within
`stack`, where an opened one stands behind all that it still waits for. -/
private def order (uses : Name → List Name) (waiting opened stack : List Name) (o : Order) : Order :=
  match stack with
  | [] => o
  | n :: rest =>
    if hw : n ∈ waiting then
      let next := uses n
      let loops := next.filterMap fun m =>
        if m == n || opened.contains m then some ((opened.takeWhile (· != m)).reverse ++ [n]) else none
      let loops := loops.zip (next.filter fun m => m == n || opened.contains m) |>.map fun (l, m) =>
        if m == n then [n] else m :: l
      have := List.length_erase_of_mem hw
      have := List.length_pos_of_mem hw
      order uses (waiting.erase n) (n :: opened) (next ++ stack) { o with loops := o.loops ++ loops }
    else if ho : n ∈ opened then
      if opened.head? == some n then
        have := List.length_erase_of_mem ho
        have := List.length_pos_of_mem ho
        order uses waiting (opened.erase n) rest { o with sorted := o.sorted.push n }
      else order uses waiting opened rest o
    else order uses waiting opened rest o
termination_by (2 * waiting.length + opened.length, stack.length)
decreasing_by
  all_goals simp_wf
  · apply Prod.Lex.left; omega
  · apply Prod.Lex.left; omega
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.right _ (by omega)

/-- All that these use, in order. `all` are the ones there are. -/
def orderOf (all : List Name) (uses : Name → List Name) (roots : List Name) : Order :=
  order uses all [] roots {}

private def example_ (edges : List (String × List String)) (root : String) : List String × List (List String) :=
  let o := orderOf (edges.map fun e => ⟨"m", e.1⟩) (fun n => ((edges.lookup n.name).elim [] id).map (⟨"m", ·⟩)) [⟨"m", root⟩]
  (o.sorted.toList.map (·.name), o.loops.map (·.map (·.name)))

#guard example_ [("a", ["b", "c"]), ("b", ["d"]), ("c", ["d", "b"]), ("d", []), ("e", [])] "a" ==
  (["d", "b", "c", "a"], [])
#guard example_ [("a", ["b"]), ("b", ["c", "b"]), ("c", ["d"]), ("d", ["b"])] "a" ==
  (["d", "c", "b", "a"], [["b"], ["b", "c", "d"]])

end Tazuna.Check
