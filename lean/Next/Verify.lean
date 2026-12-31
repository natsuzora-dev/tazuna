import Next.Verify.Sound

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

structure Passed where
  /-- Rules that were asked wherever `Meaning` asks them, and held. -/
  judged : List Target
  /-- Deadlines asked after each message of another that the trace has. -/
  judgedPartly : List Target
  /-- Rules that ask for what the trace may lack. Nothing is said of them. -/
  notJudged : List Target
  /-- Parties whose promises and deadlines were not looked at. -/
  others : List String
  /-- `sent` lines without `ago`: how late their messages were is not known, only that they were not late
  counted from the line. -/
  noAgo : List Nat

inductive Answer where
  | passed (what : Passed)
  | stopped (why : Stop)

/-- **`verify`.** -/
def verify (spec : Spec) (text : String) : Answer := match readTrace text with
  | .error (l, b) => .stopped (.bad l b)
  | .ok (name, lines) => match place? Service.name spec.services name with
    | none => .stopped (.bad 1 (.noService name))
    | some i => match plan lines with
      | .error (l, b) => .stopped (.bad l (.order b))
      | .ok (now, items) =>
          let s := spec.services[i]
          let others := spec.others i
          match followAll s others now items with
          | some why => .stopped why
          | none => .passed {
              judged := judged s others, judgedPartly := judgedPartly s others, notJudged := notJudged s others
              others := others.map (·.name)
              noAgo := lines.filterMap fun | (n, .in_ (.sent _ none _)) => some n | _ => none }

/-- **What `passed` says.** The text is a trace of one service of the spec. There is a run of that service,
as `Meaning` has it, from the start on, and one way to give the names of the trace to ids, no two names to one id,
such that the trace tells of this run (`Tells`): each `in` line is the turn that the run takes next, and the
`out` lines after it are what the spec does in that turn. Whatever the run breaks of the service's rules is told in
`notJudged`.

What the others break in this run (`b.theirs`) is not looked at. Where that is nothing, the run ends in a
state that `RightAlone` speaks of (`runFrom_reached`). -/
theorem verify_passed {spec : Spec} {text : String} {p : Passed} (h : verify spec text = .passed p) :
    ∃ (lines : List (Nat × Line)) (i : Fin spec.services.length) (now : Int) (items : List Item)
      (made : String → Option Ident) (turns : List (Turn spec.services[i] (spec.others i))) (b : After spec.topics),
      readTrace text = .ok (spec.services[i].name, lines) ∧ plan lines = .ok (now, items) ∧
      (∀ x y id, made x = some id → made y = some id → x = y) ∧
      Tells made {} (start spec.services[i] now) items turns ∧
      runFrom spec.services[i] (spec.others i) now turns = some b ∧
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
          exact ⟨lines, i, now, items, made, turns, b, by rw [hn]; exact hr, hp, one, tells, run, broken⟩

/-! ## As a line of JSON -/

def Target.json : Target → Json
  | .promise topic rule => .obj [("tag", .str "promise"), ("topic", .str topic), ("rule", .str rule)]
  | .ensures command rule => .obj [("tag", .str "ensures"), ("command", .str command), ("rule", .str rule)]
  | .always rule => .obj [("tag", .str "always"), ("rule", .str rule)]
  | .deadline rule => .obj [("tag", .str "deadline"), ("rule", .str rule)]
  | .rowTooLate timer => .obj [("tag", .str "rowTooLate"), ("timer", .str timer)]
  | .timeStands => .obj [("tag", .str "timeStands")]

private def why (tag : String) (fields : List (String × Json)) : Json := .obj (("tag", .str tag) :: fields)

def Bad.json : Bad → Json
  | .notJson w => why "notJson" [("why", .str w)]
  | .notALine w => why "notALine" [("why", .str w)]
  | .otherFormat n => why "otherFormat" [("found", .num n), ("known", .num format)]
  | .noService n => why "noSuch" [("kind", .str "service"), ("name", .str n)]
  | .noSuch k n => why "noSuch" [("kind", .str k), ("name", .str n)]
  | .value w e => why "value" [("of", .str w), ("why", .str e)]
  | .notMade n => why "idNotShown" [("id", .str n)]
  | .order .nothingIn => why "nothingIn" []
  | .order .outFirst => why "outFirst" []
  | .order (.idTwice i) => why "idTwice" [("id", .str i)]
  | .order (.arrivalNotSent i) => why "arrivalNotSent" [("id", .str i)]

def Differs.json : Differs → Json
  | .outs missing extra =>
      let lines (os : List OutLine) : Json := .arr (os.map fun o => (Line.out o).write)
      why "outs" [("missing", lines missing), ("extra", lines extra)]
  | .timerNotDue due => why "timerNotDue" [("due", due.elim .null .num)]
  | .late timers messages => why "late" [
      ("timers", .arr (timers.map fun (n, k, t) => .obj [("name", .str n), ("key", k), ("latest", .num t)])),
      ("messages", .arr (messages.map fun (i, t) => .obj [("id", .str i), ("latest", .num t)]))]
  | .notPossible => why "notPossible" []

private def told (kind : String) (line : Nat) (fields : List (String × Json)) : Json :=
  .obj (("kind", .str s!"Verify.{kind}") :: ("line", .num line) :: fields)

def Stop.json : Stop → Json
  | .bad l b => told "malformed" l [("cause", b.json)]
  | .differs l d => told "differs" l [("cause", d.json)]
  | .broken l rules => told "broken" l [("rules", .arr (rules.map Target.json))]
  | .undecided l => told "undecided" l []

/-- What the recorder has to keep, since no trace can show it. -/
def ofRecorder : List String := ["traceFaithful", "inputsOneAtATime", "timeOnClockLines", "stateDurable"]

def Passed.json (p : Passed) : Json := .obj [
  ("kind", .str "Verify.passed"), ("judged", .arr (p.judged.map Target.json)),
  ("judgedOfWhatIsLogged", .arr (p.judgedPartly.map Target.json)), ("notJudged", .arr (p.notJudged.map Target.json)),
  ("assumes", .arr (ofRecorder.map (fun t => .obj [("tag", .str t), ("checkedBy", .str "recorder")]) ++
    p.others.map (fun n => .obj [("tag", .str "keepsItsWord"), ("party", .str n), ("checkedBy", .null)]) ++
    p.noAgo.map fun n => .obj [("tag", .str "messageNotLate"), ("line", .num n), ("checkedBy", .null)]))]

def Answer.json : Answer → Json
  | .passed p => p.json
  | .stopped w => w.json

end Tazuna.Verify
