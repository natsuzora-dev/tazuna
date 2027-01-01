import Tazuna.Meaning.State
import Tazuna.Meaning.Step
import Tazuna.Meaning.Judge
import Tazuna.Meaning.Alone
import Tazuna.Meaning.Kept
import Tazuna.Meaning.Together
import Tazuna.Meaning.Clock
import Tazuna.Meaning.Goes
import Tazuna.Meaning.Endless
import Tazuna.Meaning.Fit
import Tazuna.Meaning.Value
import Tazuna.Meaning.Run

/-! What a spec means, in the order to read it:

- `State`: what there is at one moment, and what a rule is given of it.
- `Step`: what a service can do, what it does, and when the clock may go on.
- `Judge`: when each rule is judged, and what is then broken.
- `Alone`: when a service is right by itself, and when a company outside can keep its word.
- `Together`: all services at once, and the runs of the whole in which some rules were not broken.

What `prove` shows of these runs is in `Prove.Spec`: a rule at a time, and **where every rule holds**, `all_hold`.

The rest is about these. `Clock`: an hour at once is each of its milliseconds. `Goes` and `Endless`: time never
stops, in a service and in the whole. `Fit`: what `Check` refuses. `Value`: the state as a value of the language, for
questions. `Run`: a run written out, for examples and traces. `Kept`: what every state of a run has. -/
