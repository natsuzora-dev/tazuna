import Tazuna.Verify.Sound

/-! `verify`: the text of a trace, held against a spec. In the order to read:

- `Trace.Line`: the format. `Trace.Value`: what a value looks like in it. `Trace.Plan`: what happens after what.
- `Verify.Means`: what each line asks of the spec, and what it is that a trace tells of a run.
- `Verify.Judged`: which rules one log can judge. `Verify.Judge`: asking them after each step of a long one.
- `Verify.Names` and `Verify.Match`: which name is which id.
- `Verify.Run`: line after line. `Verify.Sound`: **what it means that a trace passes.** -/

namespace Tazuna.Verify

open Tazuna.Core Tazuna.Trace Tazuna.Meaning

/-! ## Reading -/

/-- The lines of a text with their numbers. The last may end with a line break. -/
def numbered (text : String) : List (Nat × String) :=
  let ls := text.splitOn "\n"
  let ls := if ls.getLast? == some "" then ls.dropLast else ls
  ls.zipIdx 1 |>.map fun (l, n) => (n, l)

def readLine (l : Nat × String) : Except (Nat × Bad) (Nat × Line) := match Json.parse l.2 with
  | .error e => .error (l.1, .notJson e)
  | .ok j => match Line.read j with
    | .error e => .error (l.1, .notALine e)
    | .ok x => .ok (l.1, x)

/-- The service that the header names, and the lines after it. -/
def readTrace (text : String) : Except (Nat × Bad) (String × List (Nat × Line)) :=
  match numbered text with
  | [] => .error (1, .notALine "there is no header")
  | (_, h) :: ls => match Json.parse h with
    | .error e => .error (1, .notJson e)
    | .ok (.obj fields) => match headerKeys.readAll [] fields with
      | .error e => .error (1, .notALine e)
      | .ok (n, service) =>
          if n = format then (mapOk readLine ls).map (service, ·) else .error (1, .otherFormat n)
    | .ok _ => .error (1, .notALine "it is no object")

/-! ## The answer -/

structure Passed (spec : Spec) where
  service : Fin spec.services.length
  /-- Deadlines asked after each message of another that the trace has. -/
  judgedPartly : List Target
  /-- Rules that ask for what the trace may lack. Nothing is said of them. -/
  notJudged : List Target
  /-- The numbers of the `sent` lines without `ago`: how late their messages were is not known, only that they were not late
  counted from the line. -/
  noAgo : List Nat

inductive Answer (spec : Spec) where
  | passed (what : Passed spec)
  /-- The line is none of a trace of this spec. -/
  | malformed (line : Nat) (why : Bad)
  | stopped (service : Fin spec.services.length) (why : Stop)

/-- **`verify`.** -/
def verify (spec : Spec) (text : String) : Answer spec := match readTrace text with
  | .error (l, b) => .malformed l b
  | .ok (name, lines) => match place? Service.name spec.services name with
    | none => .malformed 1 (.noService name)
    | some i => match plan lines with
      | .error (l, b) => .malformed l (.order b)
      | .ok (now, items) =>
          let s := spec.services[i]
          let others := spec.others i
          match followAll s others now items with
          | some why => .stopped i why
          | none => .passed {
              service := i, judgedPartly := judgedPartly s others, notJudged := notJudged s others
              noAgo := lines.filterMap fun | (n, .in_ (.sent _ none _)) => some n | _ => none }

/-- **What `passed` says.** The text is a trace of `p.service`. There is a run of that service,
as `Meaning` has it, from the start on, and one way to give the names of the trace to ids, no two names to one id,
such that the trace tells of this run (`Tells`): each `in` line is the turn that the run takes next, and the
`out` lines after it are what the spec does in that turn. Whatever the run breaks of the service's rules is told in
`notJudged`.

What the others break in this run (`b.theirs`) is not looked at. Where that is nothing, the run ends in a
state that `RightAlone` speaks of (`runFrom_reached`). -/
theorem verify_passed {spec : Spec} {text : String} {p : Passed spec} (h : verify spec text = .passed p) :
    ∃ (lines : List (Nat × Line)) (now : Int) (items : List Item)
      (made : String → Option Ident) (turns : List (Turn spec.services[p.service] (spec.others p.service))) (b : After spec.topics),
      readTrace text = .ok (spec.services[p.service].name, lines) ∧ plan lines = .ok (now, items) ∧
      (∀ x y id, made x = some id → made y = some id → x = y) ∧
      Tells made {} (start spec.services[p.service] now) items turns ∧
      runFrom spec.services[p.service] (spec.others p.service) now turns = some b ∧
      ∀ x, x ∈ b.mine → x ∈ p.notJudged := by
  unfold verify at h
  split at h
  · cases h
  · rename_i name lines hr
    split at h
    · cases h
    · rename_i i hi
      split at h
      · cases h
      · rename_i now items hp
        dsimp only at h
        split at h
        · cases h
        · rename_i hf
          cases h
          obtain ⟨made, turns, b, one, tells, run, broken⟩ := followAll_passed hf
          have hn : spec.services[i].name = name := by simpa using List.find?_some hi
          exact ⟨lines, now, items, made, turns, b, by rw [hn]; exact hr, hp, one, tells, run, broken⟩

/-! ## What is wrong with a line, in words -/

def Bad.message : Bad → String
  | .notJson why => s!"This line is no JSON: {why}. Write one JSON object on each line."
  | .notALine why => s!"This is no line of a trace: {why}. Write it as the trace format says."
  | .otherFormat n => s!"The trace is of format {n}, and this tazuna reads format {format}. Record it again."
  | .noService n => s!"`{n}` is no service of this spec. Write the name of the service that was recorded."
  | .noSuch kind n => s!"`{n}` is no {kind}. Write its name as it is in the spec."
  | .value what why => s!"In {what} {why}. Write the value as its type in the spec says."
  | .notMade n => s!"The id `{n}` stands here as one that the service made, and no line before has an event or a message \
      that made it. Write an id from outside as a text."
  | .order .nothingIn => "The trace ends after its header. Record at least one input."
  | .order .outFirst => "The service does something before anything reached it. Write the input that it answers before it."
  | .order (.idTwice i) => s!"The id `{i}` was given to another line before. Give each ask and each message an id of its own."
  | .order (.arrivalNotSent i) => s!"A message `{i}` arrives, and no `sent` line before has it. Write what was sent, and by \
      whom, before it arrives."

end Tazuna.Verify
