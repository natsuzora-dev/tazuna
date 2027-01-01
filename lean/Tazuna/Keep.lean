import Tazuna.Keep.Run

/-! Answers that are kept from one run to the next, and several z3 at once. In the order to read:
- `Key`: what a question is, in bytes. Two questions with one key are one question.
- `Kept`: what a file holds of an answer, and **what it is worth when it is read again**.
- `Store`: the files, and who is at work on which key.
- `Run`: a plan of `Prove`, run by many z3 with a store. -/