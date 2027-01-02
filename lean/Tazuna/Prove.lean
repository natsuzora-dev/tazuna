import Tazuna.Prove.Rests
import Tazuna.Prove.Run
import Tazuna.Prove.Shown
import Tazuna.Prove.Spec

/-! From the questions of a spec to a verdict about each of its rules. In the order to read:
- `Plan`: questions asked in rounds. Who answers them, and how many at once, is not said.
- `Rests`: `whole`, all that is asked of a spec, and what each rule then rests on.
- `Spec`: **what those verdicts say of the spec**: `holds_if`, `holds_in_step_if`, `holds_always`, `word_if`, and
  `all_hold` where every rule holds. A reader who wants only what is proved ends here.

How one question is answered. Nothing of it has to be believed:
- `Talk` and `Answer`: what a solver is told, and what it says. `Run`: the same with a z3 that runs.
- `Model`, `Told` and `State`: what its values make of a formula, what it was told so far, and the state they are.
- `Search`: what it knows, and how it reads those values. `Sums`: what it says of sums.
- `Rounds`: round after round, until it is proved, a state breaks it, or it is given up.
- `Prove`: a search, then which rules its proof used, and the script of these, which is settled.
- `Sound`: **what an answer says**, whatever the search did: `Proof.is_true`.
- `Small` and `Shown`: a state that breaks a rule, made small, and the step from it that a person is shown. -/