import Tazuna.Syntax

/-! What `Check` says of a spec that it does not take: what is wrong, where the author wrote it, and what
to write in its place. -/

namespace Tazuna.Check

open Syntax (Span Program)

/-- The kinds of finding. -/
inductive FindingKind where
  /-- a fault of tazuna and not of the spec -/
  | bug
  -- Gleam that has no meaning in a spec
  | float | highCodePoint | bitArray | panic | todo | echo | letAssert | assert
  | listPattern | stringPrefixPattern | external | foreignFunction | foreignType
  | recursion | recursiveType | incomparable | functionInData | structureValue
  | annotationNeeded | unwrittenEvents
  -- a spec that is not one
  | noSpec | notFunctionBody | nameNotLiteral | nameCharacters | duplicateName | tableKey | notPlain
  | duplicateSender | heardTwice | hearsItself | nobodyHears | nobodySends | unheard | otherEvent | noDelay | minimum | startBreaks | limit | pastBounds
  deriving DecidableEq, Repr, Inhabited

namespace FindingKind

def name : FindingKind → String
  | .bug => "Internal.error"
  | .float => "Restricted.float"
  | .highCodePoint => "Restricted.highCodePoint"
  | .bitArray => "Restricted.bitArray"
  | .panic => "Restricted.panic"
  | .todo => "Restricted.todo"
  | .echo => "Restricted.echo"
  | .letAssert => "Restricted.letAssert"
  | .assert => "Restricted.assert"
  | .listPattern => "Restricted.listPattern"
  | .stringPrefixPattern => "Restricted.stringPrefixPattern"
  | .external => "Restricted.external"
  | .foreignFunction => "Restricted.foreignFunction"
  | .foreignType => "Restricted.foreignType"
  | .recursion => "Restricted.recursion"
  | .recursiveType => "Restricted.recursiveType"
  | .incomparable => "Restricted.incomparable"
  | .functionInData => "Restricted.functionInData"
  | .structureValue => "Restricted.structureValue"
  | .annotationNeeded => "Restricted.annotationNeeded"
  | .unwrittenEvents => "Restricted.unwrittenEvents"
  | .noSpec => "Illegal.noSpec"
  | .notFunctionBody => "Illegal.notFunctionBody"
  | .nameNotLiteral => "Illegal.nameNotLiteral"
  | .nameCharacters => "Illegal.nameCharacters"
  | .duplicateName => "Illegal.duplicateName"
  | .tableKey => "Illegal.tableKey"
  | .notPlain => "Illegal.notPlain"
  | .duplicateSender => "Illegal.duplicateSender"
  | .heardTwice => "Illegal.heardTwice"
  | .hearsItself => "Illegal.hearsItself"
  | .nobodyHears => "Illegal.nobodyHears"
  | .nobodySends => "Illegal.nobodySends"
  | .unheard => "Illegal.unheard"
  | .otherEvent => "Illegal.otherEvent"
  | .noDelay => "Illegal.noDelay"
  | .minimum => "Illegal.minimum"
  | .startBreaks => "Illegal.startBreaks"
  | .limit => "Illegal.limit"
  | .pastBounds => "Illegal.pastBounds"

/-- All that a spec can be refused for. -/
def all : List { k : FindingKind // k ≠ .bug } :=
  [⟨.float, nofun⟩, ⟨.highCodePoint, nofun⟩, ⟨.bitArray, nofun⟩, ⟨.panic, nofun⟩, ⟨.todo, nofun⟩,
    ⟨.echo, nofun⟩, ⟨.letAssert, nofun⟩, ⟨.assert, nofun⟩, ⟨.listPattern, nofun⟩, ⟨.stringPrefixPattern, nofun⟩,
    ⟨.external, nofun⟩, ⟨.foreignFunction, nofun⟩, ⟨.foreignType, nofun⟩, ⟨.recursion, nofun⟩, ⟨.recursiveType, nofun⟩,
    ⟨.incomparable, nofun⟩, ⟨.functionInData, nofun⟩, ⟨.structureValue, nofun⟩, ⟨.annotationNeeded, nofun⟩, ⟨.unwrittenEvents, nofun⟩,
    ⟨.noSpec, nofun⟩, ⟨.notFunctionBody, nofun⟩, ⟨.nameNotLiteral, nofun⟩, ⟨.nameCharacters, nofun⟩, ⟨.duplicateName, nofun⟩,
    ⟨.tableKey, nofun⟩, ⟨.notPlain, nofun⟩, ⟨.duplicateSender, nofun⟩, ⟨.heardTwice, nofun⟩, ⟨.hearsItself, nofun⟩,
    ⟨.nobodyHears, nofun⟩, ⟨.nobodySends, nofun⟩, ⟨.unheard, nofun⟩, ⟨.otherEvent, nofun⟩, ⟨.noDelay, nofun⟩, ⟨.minimum, nofun⟩, ⟨.startBreaks, nofun⟩, ⟨.limit, nofun⟩,
    ⟨.pastBounds, nofun⟩]

theorem mem_all (k : FindingKind) (h : k ≠ .bug) : ⟨k, h⟩ ∈ all := by
  cases k <;> first | exact absurd rfl h | simp [all]

end FindingKind

/-- A place in the author's text. -/
structure Place where
  path : String
  at_ : Span
  deriving DecidableEq, Repr, Inhabited, Hashable

structure Finding where
  kind : FindingKind
  at_ : Option Place
  message : String
  deriving DecidableEq, Repr, Inhabited

/-- The line and the column of a byte, both from 1. A column counts code points. -/
def lineAndColumn (text : String) (byte : Nat) : Nat × Nat :=
  let (_, line, column) := text.foldl (init := (0, 1, 1)) fun (seen, line, column) c =>
    if seen ≥ byte then (seen, line, column)
    else if c == '\n' then (seen + 1, line + 1, 1)
    else (seen + c.utf8Size, line, column + 1)
  (line, column)

/-- `file:line:column kind: message`. -/
def Finding.show (p : Program) (f : Finding) : String :=
  let place := match f.at_ with
    | none => ""
    | some a =>
      let text := (p.modules.find? fun (m : Syntax.Module) => m.path == a.path).elim "" (·.text)
      let (line, column) := lineAndColumn text a.at_.start
      s!"{a.path}:{line}:{column} "
  s!"{place}{f.kind.name}: {f.message}"

/-! ## Finding more than one mistake -/

/-- What there is of it, so that one mistake does not hide another. -/
def attempt {σ α : Type} (x : OptionT (StateM σ) α) : OptionT (StateM σ) (Option α) := OptionT.lift x.run

/-- All of them, each looked at though another one failed. -/
def every {σ α β : Type} (f : α → OptionT (StateM σ) β) (xs : List α) : OptionT (StateM σ) (List β) := do
  match (← xs.mapM fun x => attempt (f x)).mapM id with
  | some ys => return ys
  | none => failure

end Tazuna.Check
