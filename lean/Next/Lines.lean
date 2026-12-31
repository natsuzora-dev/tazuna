import Next.Explore
import Next.Kinds
import Next.Questions.Rules

/-! What each command found out, as lines. All here is worked out from values: what reads, asks and writes is in
`Next.Commands`. -/

namespace Tazuna.Lines

open Tazuna.Core Tazuna.Trace Tazuna.Meaning Tazuna.Kinds Tazuna.Say
open Tazuna.Questions (RuleOf rulesOf Cause)
open Tazuna.Explore (Aim)

def arguments (message : String) : Said := ⟨.arguments, message, ()⟩
def system (message : String) : Said := ⟨.system, message, ()⟩
def internal (message : String) : Said := ⟨.internal, message, ()⟩

/-! ## `check` -/

/-- Where no place is known, the root module's first line stands for the spec. -/
def ofFinding (p : Syntax.Program) (f : Check.Finding) : Said :=
  let root := (p.modules.find? (·.name == p.root)).elim p.root fun (m : Syntax.Module) => m.path
  let (path, line, column) := match f.at_ with
    | none => (root, 1, 1)
    | some a =>
      let (line, column) := Check.lineAndColumn ((p.modules.find? fun (m : Syntax.Module) => m.path == a.path).elim "" (·.text)) a.at_.start
      (a.path, line, column)
  if h : f.kind = Check.Kind.bug then internal (if f.at_.isSome then s!"{path}:{line}:{column}: {f.message}" else f.message)
  else ⟨.refused f.kind h, path, line, column, f.message, ()⟩

def checked (root : String) (c : Check.Checked) : Said :=
  ⟨.checkPassed, root, c.spec.services.map (·.name), c.spec.externals.map (·.name), c.models.map (·.name), ()⟩

/-! ## `prove` -/

/-- What is believed of each company outside, where it promises anything. -/
def assumed (spec : Spec) : List Said :=
  spec.externals.filterMap fun x =>
    let p := x.toParty
    let rules : List Parts := p.sends.flatMap (fun (o : Sends spec.topics) =>
        o.promises.map fun r => ruleOfParty p (.promise (spec.topics.get o.topic).name r.name)) ++
      p.deadlines.map fun d => ruleOfParty p (.deadline d.name)
    if rules.isEmpty then none else some ⟨.assumed, p.name, rules, ()⟩

/-- The kind of step that a question is about, as the `in` line of a trace calls it. -/
private def stepAsked : Cause → String × String
  | .command n => ("command", n)
  | .hear n => ("arrival", n)
  | .fire n => ("timer", n)
  | .says p | .answers p => ("sent", p)
  | .clock => ("clock", "")

/-- One answer that is no proof, and `none` where it says of a state what is not so. -/
private def open_ (spec : Spec) (a : Prove.Answered) : Option (List OpenEntry) := match a.how with
  | .proved => some []
  | .gaveUp why => some [⟨2, stepAsked a.q.cause, why.text, ()⟩]
  | .open e h => match Prove.shown spec a.q (Prove.small ⟨e, h⟩).1 with
    | .broken s => some [⟨0, s⟩]
    | .noMessage s => some [⟨1, s⟩]
    | .wrong => none

/-- What is said of a rule. `lookedFor` is whether a run was looked for, too, and none was found. -/
def verdict (spec : Spec) (lookedFor : Bool) (r : RuleOf) : Prove.Judged → Said
  | .holds [] => ⟨.holds, r.parts spec, ()⟩
  | .holds restsOn => ⟨.holdsIf, r.parts spec, restsOn.map (·.parts spec), ()⟩
  | .brokenAtStart => internal s!"`{(r.parts spec).text}` is broken at the start, and `check` let the spec through"
  | .open as =>
    let found := (as.map fun a => Task.spawn fun _ => open_ spec a).map Task.get
    if found.any Option.isNone then internal s!"a state found for `{(r.parts spec).text}` does not break it when the step is played"
    else match (found.filterMap id).flatten with
      | [] => internal s!"`{(r.parts spec).text}` is open, and no question of it is"
      | x :: xs => ⟨.undecided, r.parts spec, ⟨x :: xs, List.cons_ne_nil _ _⟩, if lookedFor then some (true, ()) else none, ()⟩

/-! ## `explore` -/

variable {ts : Topics} {s : Service ts} {others : List (Party ts)}

def violated (file : String) (b : Explore.Broken s others) (w : Explore.Written s others) : Said :=
  match Explore.lastStep b w with
  | some step => ⟨.violated, ruleOf s b.what, file, step, ()⟩
  | none => internal s!"the last step of the run that breaks `{(ruleOf s b.what).text}` cannot be shown"

def tried (model : Model) (found : Explore.Explored s others) (stoppedBy : List Parts) : Said :=
  let aims := (found.findings.map fun f => (f.aim, f.lines.isSome)).filter fun (a, _) => !(a matches .breaks _)
  ⟨.tried, s.name, model.name, found.runs, found.steps, (aims.filter (·.2)).map (·.1.parts s),
    (aims.filter (!·.2)).map (·.1.parts s), stoppedBy, ()⟩

/-! ## `verify` -/

private def atInput (trace service : String) (a : Verify.At) :
    (rest : List Part) → Row rest → Row (atInputFields ++ rest)
  | _, r => (trace, service, a.line, a.now, a.input, r)

private def late (l : Verify.TooLate) : Row tooLateFields := (l.rule, l.late)

/-- What `verify` says of the trace in this file. -/
def judgedTrace (spec : Spec) (file : String) : Verify.Answer spec → Said
  | .passed p =>
    let s? := spec.services.find? (·.name == p.service)
    let named (ts : List Target) : List Parts := s?.elim [] fun s => ts.map (ruleOf s)
    ⟨.passed, file, p.service, named p.notJudged, named p.judgedPartly, p.noAgo, ()⟩
  | .malformed line why => ⟨.malformed, file, line, why.message, ()⟩
  | .stopped i why =>
    let s := spec.services[i]
    match why with
    | .bad line why => ⟨.malformed, file, line, why.message, ()⟩
    | .undecided line => ⟨.verifyUndecided, file, s.name, line, ()⟩
    | .broken a rules l => ⟨.broken, atInput file s.name a _ (rules.map (ruleOf s), l.map late, ())⟩
    | .differs a why => ⟨.differs, atInput file s.name a _ (match why with
        | .outs onlyInSpec onlyInTrace => ⟨0, onlyInSpec, onlyInTrace, ()⟩
        | .timerNotDue due => ⟨1, due.map (·, ()), ()⟩
        | .late what => ⟨2, what.map late, ()⟩
        | .notPossible => ⟨3, ()⟩, ())⟩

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
  let made := Explore.generate model s (spec.others i) seed (runs := runCount)
  let tasks := made.runs.map fun r => Task.spawn fun _ => passing? spec r.text
  let runs := tasks.filterMap Task.get
  if runs.length != runCount then .error s!"of {runCount} runs of `{s.name}`, {runs.length} were written and pass `verify`"
  else .ok { service := s.name, runs, notTaken := made.notTaken.map (·.parts s)
             inputs := (made.runs.map fun r => r.lines.countP (· matches .in_ _)).sum }

def written {spec : Spec} (model : Model) (seed : Nat) (directory : String) (l : Long spec) : Said :=
  ⟨.written, l.service, model.name, seed, directory, l.runs.length, l.inputs, l.notTaken, ()⟩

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

/-- The one that is most like it. -/
def nearest (asked : String) (names : List String) : Option String :=
  (names.foldl (init := none) fun best n =>
    let d := distance asked n
    match best with
    | some (_, least) => if d < least then some (n, d) else best
    | none => some (n, d)).map (·.1)

#guard nearest "lending.always.a_loan_is_of_a_book" ["lending.always.a_book", "lending.always.a_loan_is_of_one_book"] ==
  some "lending.always.a_loan_is_of_one_book"

private def nearestIs (asked : String) (names : List String) : String :=
  (nearest asked names).elim "" fun n => s!" The nearest is `{n}`."

def noModel (root asked : String) (models : List Model) : Said := arguments <|
  if models.isEmpty then s!"`{root}` has no model. Write a function in it that returns a `tazuna.Model`, and name it with `--model`."
  else s!"`{root}` has no model `{asked}`. It has {", ".intercalate (models.map (s!"`{·.name}`"))}."

/-- A name and its first parts up to each dot: all that `--only` takes for it. -/
def withFirstParts (name : String) : List String :=
  let parts := name.splitOn "."
  (List.range parts.length).map fun n => ".".intercalate (parts.take (n + 1))

def noName (root asked : String) (names : List Parts) : Said := arguments <|
  s!"Nothing in `{root}` is named `{asked}`: `--only` takes the whole name of a rule or of something that can happen, or \
    its first parts up to a dot.{nearestIs asked (names.flatMap (withFirstParts ·.text)).eraseDups}"

def noKind (asked : String) : Said := arguments s!"No line has the kind `{asked}`.{nearestIs asked (all.map (info · |>.name))}"

end Tazuna.Lines
