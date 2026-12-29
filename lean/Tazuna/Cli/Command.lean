import Tazuna.Enum

namespace Tazuna.Cli

/-- A flag a command takes, written `--` and its name, then its value. -/
inductive Flag where
  | model
  | only
  | jobs
  | seed
deriving DecidableEq

ctor_names Flag

def Flag.value : Flag → String
  | .model => "<name>"
  | .only => "<prefix>"
  | .jobs | .seed => "<n>"

def Flag.spelling (f : Flag) : String := "--" ++ f.ctorName

/-- A command that takes `--model` needs it: tazuna never picks a model for the user. -/
def Flag.required : Flag → Bool
  | .model => true
  | .only | .jobs | .seed => false

def Flag.usage (f : Flag) : String :=
  let given := f.spelling ++ " " ++ f.value
  if f.required then given else "[" ++ given ++ "]"

structure Options where
  only : Option String := none
  /-- The solver questions run at once; 0 would run none, so it is positive. -/
  jobs : { n : Nat // 0 < n } := ⟨4, by decide⟩

structure Given where
  model : Option String := none
  seed : UInt64 := 1
  opts : Options := {}

/-- The flags with `flag` given `value`; none for a `--jobs` that is no positive number, or
a `--seed` past 64 bits, which would give the runs of a smaller one. -/
def Given.set (g : Given) : (flag : Flag) → (value : String) → Option Given
  | .model, m => some { g with model := some m }
  | .only, p => some { g with opts.only := some p }
  | .jobs, n => n.toNat?.bind fun j => if h : 0 < j then some { g with opts.jobs := ⟨j, h⟩ } else none
  | .seed, n => n.toNat?.bind fun s => if s < UInt64.size then some { g with seed := s.toUInt64 } else none

inductive SpecCommand where
  | check
  | verify (dir : String)
  | prove (model : String) (opts : Options)
  | explore (model : String) (opts : Options)
  | generate (model : String) (seed : UInt64)

/-- What a command line asks for. A command that reads a spec takes the spec's root module first; the launcher converts
that module to the IR before the engine runs the command. -/
inductive Command where
  | onSpec (root : String) (c : SpecCommand)
  | explain (kind : Option String)

/-- A command line's first word, the words after it and the flags it takes, as the usage line writes them. -/
structure Word where
  name : String
  args : List String
  /-- An argument after `args` that a line may leave out. -/
  optional : Option String := none
  flags : List Flag := []
  /-- The command a line of the word makes of its words and flags, none when the line lacks `--model`. -/
  build : Vector String args.length → Option String → Given → Option Command

def words : List Word :=
  [{ name := "check", args := ["<root>"], build := fun a _ _ => some (.onSpec a[0] .check) },
    { name := "verify", args := ["<root>", "<traces-dir>"],
      build := fun a _ _ => some (.onSpec a[0] <| .verify a[1]) }] ++
  [("prove", SpecCommand.prove), ("explore", .explore)].map (fun (name, command) =>
    { name, args := ["<root>"], flags := [.model, .only, .jobs],
      build := fun a _ g => (.onSpec a[0] <| command · g.opts) <$> g.model }) ++
  [{ name := "generate", args := ["<root>"], flags := [.model, .seed],
      build := fun a _ g => (.onSpec a[0] <| .generate · g.seed) <$> g.model },
    { name := "explain", args := [], optional := some "<kind>", build := fun _ kind _ => some (.explain kind) }]

def usage : String :=
  "usage: " ++ " | ".intercalate (words.map fun w =>
    " ".intercalate (w.name :: w.args ++ w.optional.toList.map (s!"[{·}]") ++ w.flags.map (·.usage)))

/-- A word that reads as a flag: an argument never starts so, so `prove --jobs` lacks its root. -/
def isFlag (word : String) : Bool := word.startsWith "--"

/-- Why the word is no flag of the command: it is one the command does not take, or no flag. -/
def Word.notTaken (w : Word) (word : String) : String :=
  if isFlag word && !w.flags.any (·.spelling == word) then s!"{w.name} takes no {word}; {usage}" else usage

/-- The flags the words give: flags of the command, each once and followed by its value. -/
def Given.parse (w : Word) : List String → Except String Given :=
  go {} []
where
  go (g : Given) (seen : List Flag) : List String → Except String Given
    | [] => return g
    | word :: rest => match w.flags.find? (·.spelling == word), rest with
      | some flag, value :: rest => do
        if seen.contains flag then throw usage
        let some g := g.set flag value | throw usage
        go g (flag :: seen) rest
      | some _, [] => throw usage
      | none, _ => throw (w.notTaken word)

/-- The command a whole command line names, by its name, its arguments and its flags, or what a line that names none is
told. The launcher asks for it before it builds or converts anything, and the engine reads the same line with it again,
so the two never disagree on a line. -/
def Command.parse : List String → Except String Command
  | [] => throw usage
  | word :: rest => do
    let some w := words.find? (·.name == word) | throw s!"no command is named {word}; {usage}"
    let args := rest.take w.args.length
    let rest := rest.drop w.args.length
    let (optional, rest) := match w.optional, rest with
      | some _, value :: rest => (some value, rest)
      | _, rest => (none, rest)
    if let some flag := args.find? isFlag then throw (w.notTaken flag)
    let g ← Given.parse w rest
    if h : args.length = w.args.length then
      let some c := w.build ⟨args.toArray, by simpa using h⟩ optional g | throw usage
      return c
    else throw usage

/-- The flag that asks the engine for its version, which it prints as plain text for the launcher to compare with its
own: no line of output, since a user never runs the engine. -/
def versionFlag : String := "--version"

/-- The flag before a user's command line that asks the engine, before anything is built, for the root module the line
reads, which it prints as plain text, empty for a line that reads none; or, for a line no command takes, for the line's
`Usage.arguments` line. -/
def parseFlag : String := "--parse"

/-- The flag before a command line that reads a spec, with the path of the IR the launcher converted it to. -/
def irFlag : String := "--ir"

/-- The flag after the IR's path that says the engine's standard input is a pipe the launcher holds open and writes
nothing to, so that its end means that the launcher is gone. -/
def watchFlag : String := "--watch-stdin"

end Tazuna.Cli
