import Tazuna.Linter

namespace Tazuna

/-- The values in the order `le`, each once. -/
def sortOnce {α : Type} [BEq α] (le : α → α → Bool) (xs : List α) : List α :=
  (xs.mergeSort le).foldr (fun x rest => if rest.head? == some x then rest else x :: rest) []

#guard sortOnce (· ≤ ·) [3, 1, 2, 1, 3, 3] == [1, 2, 3]

end Tazuna
