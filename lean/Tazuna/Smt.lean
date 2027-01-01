import Tazuna.Smt.Value
import Tazuna.Smt.Graph
import Tazuna.Smt.Exp
import Tazuna.Smt.Info
import Tazuna.Smt.Put
import Tazuna.Smt.Pick
import Tazuna.Smt.Differ
import Tazuna.Smt.Count
import Tazuna.Smt.Shift
import Tazuna.Smt.Swap
import Tazuna.Smt.Script
import Tazuna.Smt.Clash
import Tazuna.Smt.Text

/-! Formulas, and the script that a solver is given for them. It knows nothing of specs. In the order to read:

- `Value`: the sorts, the values and the operators.
- `Graph`: a formula, each part of it once, and what it says in a reading. `Exp`: the ways to write one.
- `Info` and `Put`: what is told of each part, and parts put into a graph.
- `Pick`: a script has no quantifier. A pick says of one binder what is so at one value, and is true in every reading.
  `Differ`, `Count`, `Shift` and `Swap`: the picks about sums.
- `Script`: **where the script has no model, no reading makes the formulas true**: `script_sound`.
- `Clash`: formulas that need no solver. `Text`: the script in SMT-LIB, which reads back as that script.

What is trusted is that z3 reads a text as `Text.read` does, and that its `unsat` is so. -/
