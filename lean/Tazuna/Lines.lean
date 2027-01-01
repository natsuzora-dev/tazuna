import Tazuna.Explore
import Tazuna.Kinds
import Tazuna.Questions.Rules

/-! What each command found out, as lines. All here is worked out from values: what reads, asks and writes is in
`Tazuna.Commands`. -/

namespace Tazuna.Lines

open Tazuna.Core Tazuna.Trace Tazuna.Meaning Tazuna.Kinds Tazuna.Say
open Tazuna.Questions (Cause rulesOf)

def arguments (message : String) : OutputLine := ⟨.arguments, "message" .= message, ()⟩
def system (message : String) : OutputLine := ⟨.system, "message" .= message, ()⟩
def internal (message : String) : OutputLine := ⟨.internal, "message" .= message, ()⟩

/-! ## `check` -/

/-- Where no place is known, the root module's first line stands for the spec. -/
def ofFinding (p : Syntax.Program) (f : Check.Finding) : OutputLine :=
  let root := (p.modules.find? (·.name == p.root)).elim p.root fun (m : Syntax.Module) => m.path
  let (path, line, column) := match f.at_ with
    | none => (root, 1, 1)
    | some a =>
      let (line, column) := Check.lineAndColumn ((p.modules.find? fun (m : Syntax.Module) => m.path == a.path).elim "" (·.text)) a.at_.start
      (a.path, line, column)
  if h : f.kind = Check.FindingKind.bug then internal (if f.at_.isSome then s!"{path}:{line}:{column}: {f.message}" else f.message)
  else ⟨.refused f.kind h, "file" .= path, "line" .= line, "column" .= column, "message" .= f.message, ()⟩

def checked (root : String) (c : Check.Checked) : OutputLine :=
  ⟨.checkPassed, "root" .= root, "services" .= c.spec.services.map (·.name), "externals" .= c.spec.externals.map (·.name),
    "models" .= c.models.map (·.name), ()⟩

/-! ## `prove` -/

/-- What is believed of each company outside, where it promises anything. -/
def assumed (spec : Spec) : List OutputLine :=
  spec.externals.filterMap fun x =>
    let p := x.toParty
    let rules : List Parts := p.sends.flatMap (fun (o : Sends spec.topics) =>
        o.promises.map fun r => ruleOfParty p (.promise (spec.topics.get o.topic).name r.name)) ++
      p.deadlines.map fun d => ruleOfParty p (.deadline d.name)
    if rules.isEmpty then none else some ⟨.assumed, "external" .= p.name, "rules" .= rules, ()⟩

/-- The kind of step that a question is about, as the `in` line of a trace calls it. -/
private def stepAsked : Cause → String × String
  | .step s _ (.command c) => ("command", s.commands[c].name)
  | .step s _ (.arrival h) => ("arrival", s.hears[h].name)
  | .step s _ (.timer t) => ("timer", s.timers[t].name)
  | .step _ _ (.says p) | .due p _ => ("sent", p.name)
  | .step _ _ .clock => ("clock", "")

/-- One answer that is no proof, and `none` where it says of a state what is not so. -/
private def open_ (a : Prove.Unproved) : Option OpenEntry := match a.how with
  | .gaveUp why => some ⟨2, "gaveUp" .= ("input" .= stepAsked a.q.cause, "why" .= why.text, ())⟩
  | .open e h => match Prove.shown a.q (Prove.small ⟨e, h⟩).1 with
    | .broken s => some ⟨0, "brokenFrom" .= s⟩
    | .noMessage s => some ⟨1, "noMessageFound" .= s⟩
    | .wrong => none

/-- What is said of a rule. `lookedFor` is whether a run was looked for, too, and none was found. -/
def verdict (spec : Spec) (lookedFor : Bool) (r : RuleOf) : Prove.Judged → OutputLine
  | .holds [] => ⟨.holds, "rule" .= r.parts spec, ()⟩
  | .holds restsOn => ⟨.holdsIf, "rule" .= r.parts spec, "theseHold" .= restsOn.map (·.parts spec), ()⟩
  | .brokenAtStart => internal s!"`{(r.parts spec).text}` is broken at the start, and `check` let the spec through"
  | .open a as =>
    let one := Task.spawn fun _ => open_ a
    let others := as.map fun a => Task.spawn fun _ => open_ a
    match one.get, others.mapM Task.get with
    | some x, some xs => ⟨.undecided, "rule" .= r.parts spec, ⟨x :: xs, List.cons_ne_nil _ _⟩,
        if lookedFor then some ("noRunFound" .= true, ()) else none, ()⟩
    | _, _ => internal s!"a state found for `{(r.parts spec).text}` does not break it when the step is played"

/-! ## `explore` -/

variable {ts : Topics} {s : Service ts} {others : List (Party ts)}

private def violated (file : String) (b : Explore.Broken s others) (w : Explore.WrittenRun s others) : OutputLine :=
  match Explore.lastStep b w with
  | some step => ⟨.violated, "rule" .= ruleOf s b.what, "trace" .= file, "lastStep" .= step, ()⟩
  | none => internal s!"the last step of the run that breaks `{(ruleOf s b.what).text}` cannot be shown"

private def tried (model : Model) (found : Explore.Explored s others) : OutputLine :=
  let stoppedBy := found.findings.filterMap fun | .broken b _ => some (ruleOf s b.what) | _ => none
  let aims := found.findings.filterMap fun
    | .broken .. | .notFound (.breaks _) | .notWritten _ => none
    | f => some (f.aim, f.lines.isSome)
  ⟨.tried, "service" .= s.name, "model" .= model.name, "newRuns" .= found.runs, "steps" .= found.steps,
    "seen" .= (aims.filter (·.2)).map (·.1.parts), "notSeen" .= (aims.filter (!·.2)).map (·.1.parts),
    "stoppedBy" .= stoppedBy, ()⟩

/-- All that `explore` can be asked for: the rules, and what can happen in each service. -/
def explorable (spec : Spec) : List Parts :=
  (rulesOf spec).map (·.parts spec) ++
    (List.finRange spec.services.length).flatMap fun i => (Explore.shows spec.services[i]).map (·.parts)

/-- What a run of this service is wanted for: each rule that is open, and of what can happen all that is asked for. -/
def wanted (spec : Spec) (isAsked : Parts → Bool) (judged : List (RuleOf × Prove.Judged)) (i : Fin spec.services.length) :
    List (Explore.Aim spec.services[i]) :=
  judged.filterMap (fun
    | (⟨.service j, t⟩, .open ..) => if j = i.1 then some (.breaks t) else none
    | _ => none) ++ (Explore.shows spec.services[i]).filter (isAsked <| ·.parts)

/-- What was found in a service. -/
structure Looked (spec : Spec) where
  service : Fin spec.services.length
  found : Explore.Explored spec.services[service] (spec.others service)

/-- All that `explore` says: of each rule the run that breaks it, or else its verdict, and what else was looked for in
each service. `fileOf` says where a run is kept. -/
def explored (spec : Spec) (model : Model) (fileOf : Parts → String) (judged : List (RuleOf × Prove.Judged))
    (looked : List (Looked spec)) : List OutputLine :=
  let broken : List (RuleOf × OutputLine) := looked.flatMap fun l => l.found.findings.filterMap fun
    | .broken b w => some (⟨.service l.service, b.what⟩, violated (fileOf (ruleOf spec.services[l.service] b.what)) b w)
    | _ => none
  -- a run was found for these, and is told as a mistake below
  let notWritten : List RuleOf := looked.flatMap fun l => l.found.findings.filterMap fun
    | .notWritten (.breaks t) => some ⟨.service l.service, t⟩
    | _ => none
  assumed spec ++
  judged.map (fun (r, j) =>
    (broken.lookup r).elim (verdict spec (r.who matches .service _ && !notWritten.contains r) r j) id) ++
  looked.flatMap fun l =>
    l.found.findings.filterMap (fun
      | .notWritten a => some (internal s!"a run was found for `{a.parts.text}`, and its lines are not that run")
      | _ => none) ++
    if l.found.findings.any (!·.aim matches .breaks _) then [tried model l.found] else []

/-! ## `verify` -/

private def atInput (trace service : String) (a : Verify.At) :
    (rest : List Part) → Row rest → Row (atInputFields ++ rest)
  | _, r => ("trace" .= trace, "service" .= service, "line" .= a.line, "now" .= a.now, "input" .= a.input, r)

private def late (l : Verify.TooLate) : Row tooLateFields := ("rule" .= l.rule, l.late)

/-- What `verify` says of the trace in this file. -/
def judgedTrace (spec : Spec) (file : String) : Verify.Answer spec → OutputLine
  | .passed p =>
    let s := spec.services[p.service]
    let named := List.map (ruleOf s)
    ⟨.passed, "trace" .= file, "service" .= s.name, "notJudged" .= named p.notJudged,
      "judgedOnlyForLoggedMessages" .= named p.judgedPartly, "delayNotKnown" .= p.noAgo, ()⟩
  | .malformed line why => ⟨.malformed, "trace" .= file, "line" .= line, "message" .= why.message, ()⟩
  | .stopped i why =>
    let s := spec.services[i]
    match why with
    | .bad line why => ⟨.malformed, "trace" .= file, "line" .= line, "message" .= why.message, ()⟩
    | .undecided line => ⟨.verifyUndecided, "trace" .= file, "service" .= s.name, "line" .= line, ()⟩
    | .broken a rules l => ⟨.broken, atInput file s.name a _ ("rules" .= rules.map (ruleOf s), "late" .= l.map late, ())⟩
    | .differs a why => ⟨.differs, atInput file s.name a _ (match why with
        | .outs onlyInSpec onlyInTrace => ⟨0, "outputs" .= ("onlyInSpec" .= onlyInSpec, "onlyInTrace" .= onlyInTrace, ())⟩
        | .timerNotDue due => ⟨1, "notDue" .= (due.map ("due" .= ·, ()), ())⟩
        | .late what => ⟨2, "late" .= ("late" .= what.map late, ())⟩
        | .notPossible => ⟨3, "notPossible" .= ()⟩, ())⟩

/-! ## `generate` -/

/-- A run in a file's text that `verify` passes. -/
abbrev Passing (spec : Spec) : Type := { text : String // ∃ p, Verify.verify spec text = .passed p }

def passing? (spec : Spec) (text : String) : Option (Passing spec) := match h : Verify.verify spec text with
  | .passed p => some ⟨text, p, h⟩
  | _ => none

/-- The runs of one service. -/
structure Long (spec : Spec) where
  service : String
  runs : List (Passing spec)
  inputs : Nat
  notTaken : List Parts

/-- How many runs `generate` writes for each service. -/
def runCount : Nat := 50

/-- A name for the file of the `i`th run, from 0 on. All are of one length, so they sort as the runs do. -/
def runFile (i : Nat) : String :=
  let digits := toString (i + 1)
  "".pushn '0' ((toString runCount).length - digits.length) ++ digits ++ ".jsonl"

/-- The long runs of a service, or what tazuna did wrong. -/
def long (spec : Spec) (model : Model) (seed : Nat) (i : Fin spec.services.length) : Except String (Long spec) :=
  let s := spec.services[i]
  let made := Explore.generate model s (Explore.near s (spec.others i)) seed (runs := runCount)
  let tasks := made.runs.map fun r => Task.spawn fun _ => passing? spec r.text
  let runs := tasks.filterMap Task.get
  if runs.length != runCount then .error s!"of {runCount} runs of `{s.name}`, {runs.length} were written and pass `verify`"
  else .ok { service := s.name, runs, notTaken := made.notTaken.map (·.parts)
             inputs := (made.runs.map fun r => r.lines.countP (· matches .in_ _)).sum }

def written {spec : Spec} (model : Model) (seed : Nat) (directory : String) (l : Long spec) : OutputLine :=
  ⟨.written, "service" .= l.service, "model" .= model.name, "seed" .= seed, "directory" .= directory,
    "runs" .= l.runs.length, "inputs" .= l.inputs, "notTaken" .= l.notTaken, ()⟩

/-! ## Names that are meant -/

/-- How many letters have to be put in, taken out or changed to come from one text to the other. -/
private def distance (a b : String) : Nat :=
  let b := b.toList
  let last := a.toList.foldl (init := List.range (b.length + 1)) fun row c =>
    let first := row.head?.elim 0 (· + 1)
    let rec next (left : Nat) : List Char → List Nat → List Nat
      | y :: ys, d :: u :: rest =>
        let here := min (min (left + 1) (u + 1)) (if y == c then d else d + 1)
        here :: next here ys (u :: rest)
      | _, _ => []
    first :: next first b row
  last.getLast?.elim 0 id

/-- The one that is most like what was asked for, where it is near: at most a third of the longer text differs, and a
little less where the two are of about one length. So GCC picks what an unknown name was meant to be
(`get_edit_distance_cutoff` in its `spellcheck.cc`). -/
def nearest (asked : String) (names : List String) : Option String :=
  let best := names.foldl (init := none) fun (best : Option (String × Nat)) n =>
    let d := distance asked n
    if best.all (d < ·.2) then some (n, d) else best
  best.bind fun (n, d) =>
    let longer := max asked.length n.length
    let most := if longer - min asked.length n.length ≤ 1 then max (longer / 3) 1 else (longer + 2) / 3
    if d ≤ most then some n else none

#guard nearest "lending.always.a_loan_is_of_a_book" ["lending.always.a_book", "lending.always.a_loan_is_of_one_book"] ==
  some "lending.always.a_loan_is_of_one_book"
#guard nearest "todo.alw" ["todo", "todo.always", "todo.always.no_title_is_empty"] == some "todo.always"
#guard nearest "payments" ["todo", "todo.always", "todo.always.no_title_is_empty"] == none

private def nearestIs (asked : String) (names : List String) : String :=
  (nearest asked names).elim "" fun n => s!" The nearest is `{n}`."

def noModel (root asked : String) (models : List Model) : OutputLine := arguments <|
  if models.isEmpty then s!"`{root}` has no model. Write a function in it that returns a `tazuna.Model`, and name it with `--model`."
  else s!"`{root}` has no model `{asked}`. It has {", ".intercalate (models.map (s!"`{·.name}`"))}."

/-- A name and its first parts up to each dot: all that `--only` takes for it. -/
def withFirstParts (name : String) : List String :=
  let parts := name.splitOn "."
  (List.range parts.length).map fun n => ".".intercalate (parts.take (n + 1))

def noName (root asked : String) (names : List Parts) : OutputLine := arguments <|
  s!"Nothing in `{root}` is named `{asked}`: `--only` takes the whole name of a rule or of something that can happen, or \
    its first parts up to a dot.{nearestIs asked (names.flatMap (withFirstParts ·.text)).eraseDups}"

def noKind (asked : String) : OutputLine := arguments s!"No line has the kind `{asked}`.{nearestIs asked (all.map (info · |>.name))}"

end Tazuna.Lines
