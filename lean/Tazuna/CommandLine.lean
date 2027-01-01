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

def Flag.Value : Flag → Type
  | .model | .only => String
  | .jobs | .seed => Nat

/-- `none` where the text is no value of this flag. -/
def Flag.read (text : String) : (f : Flag) → Option f.Value
  | .model | .only => some text
  | .jobs => text.toNat?.bind fun n => if n = 0 then none else some n
  -- a number past this gives the runs of a smaller one
  | .seed => text.toNat?.bind fun n => if n < 2 ^ 64 then some n else none

/-- What a line gives. -/
abbrev Given := (f : Flag) → Option f.Value

/-- A command: its first word, the words after it, and the flags. It is given the values of its own flags and of no
other. -/
structure Command where
  name : String
  words : List String
  needs : List Flag := []
  takes : List Flag := []
  order : Vector String words.length → (needed : ∀ f, f ∈ needs → f.Value) → (taken : ∀ f, f ∈ takes → Option f.Value) → Order

/-- How many z3 work at once changes no word of what is said. -/
private def usualJobs : Option Nat → Nat := (·.elim 4 id)

def commands : List Command := [
  { name := "check", words := ["<root>"], order := fun w _ _ => .spec w[0] .check },
  { name := "prove", words := ["<root>"], takes := [.jobs]
    order := fun w _ taken => .spec w[0] (.prove (usualJobs (taken .jobs (by simp)))) },
  { name := "explore", words := ["<root>"], needs := [.model], takes := [.only, .jobs]
    order := fun w needed taken => .spec w[0] (.explore (needed .model (by simp)) (taken .only (by simp))
      (usualJobs (taken .jobs (by simp)))) },
  { name := "generate", words := ["<root>"], needs := [.model], takes := [.seed]
    order := fun w needed taken => .spec w[0] (.generate (needed .model (by simp)) ((taken .seed (by simp)).elim 1 id)) },
  { name := "verify", words := ["<root>", "<directory>"], order := fun w _ _ => .spec w[0] (.verify w[1]) },
  { name := "explain", words := [], order := fun _ _ _ => .explain none },
  { name := "explain", words := ["<kind>"], order := fun w _ _ => .explain (some w[0]) }]

def Command.usage (c : Command) : String :=
  let flag (f : Flag) : String := s!"{f.text} {f.value}"
  " ".intercalate (c.name :: c.words ++ c.needs.map flag ++ c.takes.map fun f => s!"[{flag f}]")

private def isFlag (word : String) : Bool := word.startsWith "--"

private def flagsOf (c : Command) : List String → Given → Except String Given
  | [], given => return given
  | word :: rest, given => do
    let some f := (c.needs ++ c.takes).find? (·.text == word) | throw s!"`{c.name}` takes no `{word}`."
    if (given f).isSome then throw s!"`{word}` is given twice."
    let value :: rest := rest | throw s!"`{word}` needs a value after it."
    let some x := f.read value | throw s!"`{word}` cannot be `{value}`."
    flagsOf c rest fun g => if h : f = g then some (h ▸ x) else given g

/-- The values of these flags, or the first that has none. -/
private def allOf (values : Given) : (fs : List Flag) → Except Flag (∀ f, f ∈ fs → f.Value)
  | [] => .ok nofun
  | f :: fs => match values f with
    | none => .error f
    | some x => (allOf values fs).map fun rest g h => if e : f = g then e ▸ x else rest g (by simpa [Ne.symm e] using h)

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
  match flagsOf c (rest.drop words.length) fun _ => none with
  | .error e => throw (e ++ written)
  | .ok given => match allOf given c.needs with
  | .error f => throw s!"`{name}` needs `{f.text}`.{written}"
  | .ok needed =>
    if h : words.length = c.words.length then
      let order := c.order ⟨words.toArray, by simpa using h⟩ needed fun f _ => given f
      if order matches .spec "" _ then throw s!"`{name}` needs the name of a module for `<root>`.{written}"
      return order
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
