import Tazuna.Linter

/-! What a command line says. The launcher asks the engine for the root module of a line before it builds anything, and
the engine reads the same line again, both by `Order.read`, so the two never disagree. -/

namespace Tazuna.CommandLine

/-- What is asked of a spec. -/
inductive OfSpec where
  | check
  | prove (jobs : Nat)
  | explore (model : String) (only : Option String) (jobs : Nat)
  | generate (model : String) (seed : Nat)
  | verify (directory : String)

inductive Order where
  /-- about the spec in this module -/
  | spec (root : String) (what : OfSpec)
  | explain (kind : Option String)

inductive Flag where
  | model | only | jobs | seed
  deriving DecidableEq

def Flag.text : Flag → String
  | .model => "--model"
  | .only => "--only"
  | .jobs => "--jobs"
  | .seed => "--seed"

def Flag.value : Flag → String
  | .model | .only => "<name>"
  | .jobs | .seed => "<number>"

/-- The flags of a line. How many z3 work at once changes no word of what is said. -/
structure Given where
  model : String := ""
  only : Option String := none
  jobs : Nat := 4
  seed : Nat := 1

/-- `none` where the value is none of this flag. -/
def Given.set (g : Given) (text : String) : Flag → Option Given
  | .model => some { g with model := text }
  | .only => some { g with only := some text }
  | .jobs => text.toNat?.bind fun n => if n = 0 then none else some { g with jobs := n }
  -- a number past this gives the runs of a smaller one
  | .seed => text.toNat?.bind fun n => if n < 2 ^ 64 then some { g with seed := n } else none

/-- A command: its first word, the words after it, and the flags. -/
structure Command where
  name : String
  words : List String
  needs : List Flag := []
  takes : List Flag := []
  order : Vector String words.length → Given → Order

def commands : List Command := [
  { name := "check", words := ["<root>"], order := fun w _ => .spec w[0] .check },
  { name := "prove", words := ["<root>"], takes := [.jobs], order := fun w g => .spec w[0] (.prove g.jobs) },
  { name := "explore", words := ["<root>"], needs := [.model], takes := [.only, .jobs]
    order := fun w g => .spec w[0] (.explore g.model g.only g.jobs) },
  { name := "generate", words := ["<root>"], needs := [.model], takes := [.seed]
    order := fun w g => .spec w[0] (.generate g.model g.seed) },
  { name := "verify", words := ["<root>", "<directory>"], order := fun w _ => .spec w[0] (.verify w[1]) },
  { name := "explain", words := [], order := fun _ _ => .explain none },
  { name := "explain", words := ["<kind>"], order := fun w _ => .explain (some w[0]) }]

def Command.usage (c : Command) : String :=
  let flag (f : Flag) : String := s!"{f.text} {f.value}"
  " ".intercalate (c.name :: c.words ++ c.needs.map flag ++ c.takes.map fun f => s!"[{flag f}]")

private def isFlag (word : String) : Bool := word.startsWith "--"

private def flagsOf (c : Command) : List String → List Flag → Given → Except String (List Flag × Given)
  | [], seen, g => return (seen, g)
  | word :: rest, seen, g => do
    let some f := (c.needs ++ c.takes).find? (·.text == word) | throw s!"`{c.name}` takes no `{word}`."
    if seen.contains f then throw s!"`{word}` is given twice."
    let value :: rest := rest | throw s!"`{word}` needs a value after it."
    let some g := g.set value f | throw s!"`{word}` cannot be `{value}`."
    flagsOf c rest (f :: seen) g

/-- What the line says, or what is wrong with it and how it is written. -/
def Order.read (line : List String) : Except String Order := do
  let name :: rest := line | throw s!"Name a command: {all}."
  let named := commands.filter (·.name == name)
  if named.isEmpty then throw s!"There is no command `{name}`. The commands are {all}."
  let words := rest.takeWhile (!isFlag ·)
  let written := s!" Write `{"` or `".intercalate (named.map (·.usage))}`."
  let some c := named.find? (·.words.length == words.length)
    | throw (match words.length with
        | 0 => s!"`{name}` needs something after it.{written}"
        | 1 => s!"`{name}` needs more than one word after it.{written}"
        | n => s!"`{name}` does not take {n} words after it.{written}")
  match flagsOf c (rest.drop words.length) [] {} with
  | .error e => throw (e ++ written)
  | .ok (seen, g) =>
    if let some f := c.needs.find? (!seen.contains ·) then throw s!"`{name}` needs `{f.text}`.{written}"
    if h : words.length = c.words.length then return c.order ⟨words.toArray, by simpa using h⟩ g
    else throw written
where
  all : String := ", ".intercalate (commands.map (s!"`{·.name}`")).eraseDups

/-- Before a line: print the engine's version and, on a line of its own, the root module that the line speaks of, empty
where it speaks of none or is wrong. -/
def askFlag : String := "--ask"

/-- Before a line about a spec, with the path of the file that the launcher wrote the spec's program to. -/
def programFlag : String := "--program"

/-- After that path: the standard input is a pipe that the launcher holds open, so its end says that the launcher is
gone. -/
def watchFlag : String := "--watch-stdin"

end Tazuna.CommandLine
