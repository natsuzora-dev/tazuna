import Tazuna.Questions.Whole
import Tazuna.Questions.Word

/-! What z3 is asked of a spec, and that it is enough. In the order to read:

What is asked, each a term over a state that nobody has written down:

- `Near`: the parties as one of them sees the others, and whose word a service needs.
- `Fact`: what is given of every state that a run leads to. Nothing else is ever taken.
- `Goal`: what has to hold after an act. `Branch`: one question for each leaf of what an input answers.
- `Question`: what a question is, and when it is true. `Service`: every question of a service.
- `Company`: every question about a company outside. `Rules`: **all of a spec**, `allOf`, and about which rules.

That it is enough:

- `Known`: what is so in every state of a run in which nothing was broken yet. `Run` and `Facts`: so each fact is true.
- `After`: what the terms of an act give is what `Meaning` gives after it. `Came`: a run comes to one leaf.
- `Kept`, `Cover`: each move of a service against its questions.
- `Whole`: **rules whose questions are true hold in all runs**, of the whole (`hold_together`) and of a service among
  anyone who keeps their word (`alone_kept`).
- `Word`: a company whose questions are true can keep its word (`can_settle`).
- `Named`: the unknowns of each question have names of their own, as `Ask` needs. -/
