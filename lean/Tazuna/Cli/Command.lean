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

/-- The last stage a command runs: `prove`, `explore` and `search` each run the stages up to their own. explore and
search write their traces in `examples/generated`, which no argument names. -/
inductive Route where
  | prove
  | explore
  | search
deriving DecidableEq

ctor_names Route

inductive SpecCommand where
  | check
  | verify (dir model : String)
  | staged (route : Route) (model : String) (opts : Options)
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
    { name := "verify", args := ["<root>", "<traces-dir>"], flags := [.model],
      build := fun a _ g => (.onSpec a[0] <| .verify a[1] ·) <$> g.model }] ++
  [Route.prove, .explore, .search].map (fun r =>
    { name := r.ctorName, args := ["<root>"], flags := [.model, .only, .jobs],
      build := fun a _ g => (.onSpec a[0] <| .staged r · g.opts) <$> g.model }) ++
  [{ name := "generate", args := ["<root>"], flags := [.model, .seed],
      build := fun a _ g => (.onSpec a[0] <| .generate · g.seed) <$> g.model },
    { name := "explain", args := [], optional := some "<kind>", build := fun _ kind _ => some (.explain kind) }]

def usage : String :=
  "usage: " ++ " | ".intercalate (words.map fun w =>
    " ".intercalate (w.name :: w.args ++ w.optional.toList.map (s!"[{·}]") ++ w.flags.map (·.usage)))

/-- A word that reads as a flag: an argument never starts so, so `prove --jobs` lacks its root. -/
def isFlag (word : String) : Bool := word.startsWith "--"

/-- The flags the words give: flags of `allowed`, each once and followed by its value. -/
def Given.parse (allowed : List Flag) : List String → Option Given :=
  go {} []
where
  go (g : Given) (seen : List Flag) : List String → Option Given
    | word :: value :: rest => do
      let flag ← allowed.find? (·.spelling == word)
      if seen.contains flag then none
      go (← g.set flag value) (flag :: seen) rest
    | [_] => none
    | [] => some g

/-- The command a whole command line names: its name, its arguments and its flags, each flag once. The launcher asks
for it before it builds or converts anything, and the engine reads the same line with it again, so the two never
disagree on a line. -/
def Command.parse : List String → Option Command
  | [] => none
  | word :: rest => do
    let w ← words.find? (·.name == word)
    let args := rest.take w.args.length
    let rest := rest.drop w.args.length
    let (optional, rest) := match w.optional, rest with
      | some _, value :: rest => (some value, rest)
      | _, rest => (none, rest)
    if args.any isFlag then none
    let g ← Given.parse w.flags rest
    if h : args.length = w.args.length then
      w.build ⟨args.toArray, by simpa using h⟩ optional g
    else none

/-- The flag that asks the engine for its version, which it prints as plain text for the launcher to compare with its
own: no line of output, since a user never runs the engine. -/
def versionFlag : String := "--version"

/-- The flag before a user's command line that asks the engine, before anything is built, for the root module the line
reads, which it prints as plain text, empty for a line that reads none; or, for a line no command takes, for the line's
`Usage.arguments` line. -/
def parseFlag : String := "--parse"

/-- The flag before a command line that reads a spec, with the path of the IR the launcher converted it to. -/
def irFlag : String := "--ir"

end Tazuna.Cli
