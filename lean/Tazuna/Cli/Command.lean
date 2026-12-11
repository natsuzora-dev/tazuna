import Tazuna.Enum

namespace Tazuna.Cli

/-- A flag a command takes, written `--` and its name, then its value. -/
inductive Flag where
  | model
  | only
  | jobs
deriving DecidableEq

ctor_names Flag

/-- The flag's value, as the usage line names it. -/
def Flag.value : Flag → String
  | .model => "<name>"
  | .only => "<prefix>"
  | .jobs => "<n>"

def Flag.spelling (f : Flag) : String := "--" ++ f.ctorName

/-- A command that takes `--model` needs it: tazuna never picks a model for the user. -/
def Flag.required : Flag → Bool
  | .model => true
  | .only | .jobs => false

def Flag.usage (f : Flag) : String :=
  let given := f.spelling ++ " " ++ f.value
  if f.required then given else "[" ++ given ++ "]"

/-- What prove, explore and search are run with, besides the model. -/
structure Options where
  only : Option String := none
  /-- The solver questions run at once; 0 would run none, so it is positive. -/
  jobs : { n : Nat // 0 < n } := ⟨4, by decide⟩

/-- The flags a command line gives: the model it names, and the options. -/
structure Given where
  model : Option String := none
  opts : Options := {}

/-- The flags with `flag` given `value`; none for a `--jobs` that is no positive number. -/
def Given.set (g : Given) : (flag : Flag) → (value : String) → Option Given
  | .model, m => some { g with model := some m }
  | .only, p => some { g with opts.only := some p }
  | .jobs, n => n.toNat?.bind fun j => if h : 0 < j then some { g with opts.jobs := ⟨j, h⟩ } else none

/-- A command that runs the stages up to its own: the spec's root module, and for explore and search the directory
they write their traces in. -/
inductive Staged where
  | prove (root : String)
  | explore (root dir : String)
  | search (root dir : String)

-- In the type's own namespace, so the instance it derives is named apart from other modules' tags.
namespace Staged
ctor_tags Staged
end Staged

/-- The last stage a command runs. -/
abbrev Route := Staged.Tag

def Staged.root : Staged → String
  | .prove root | .explore root _ | .search root _ => root

/-- What a command line asks for. A command that reads a spec takes the spec's root module first; the launcher converts
that module to the IR before the engine runs the command. -/
inductive Command where
  | check (root : String)
  | verify (root dir model : String)
  | staged (s : Staged) (model : String) (opts : Options)
  | explain (kind : Option String)

namespace Command
ctor_tags Command
end Command

/-- The root module a command reads; none for `explain`, which reads no spec. -/
def Command.root : Command → Option String
  | .check root | .verify root _ _ => some root
  | .staged s _ _ => some s.root
  | .explain _ => none

/-- A command line's first word, the words after it and the flags it takes, as the usage line writes them. -/
structure Word where
  name : String
  args : List String
  flags : List Flag
  /-- The command a line of the word makes of its words and flags, none when the line lacks `--model`; none for
  `explain`, whose `<kind>` may be left out. -/
  build : Option (Vector String args.length → Given → Option Command)

/-- The words that name the command: one for each, and a staged command's per route. -/
def Command.Tag.words (t : Command.Tag) : List Word :=
  match t with
  | .check => [reads ["<root>"] [] fun a _ => some (.check a[0])]
  | .verify => [reads ["<root>", "<traces-dir>"] [.model] fun a g => (.verify a[0] a[1] ·) <$> g.model]
  | .staged => Staged.Tag.all.map fun r => match r with
    | .prove => staged r ["<root>"] fun a => .prove a[0]
    | .explore => staged r ["<root>", "<traces-dir>"] fun a => .explore a[0] a[1]
    | .search => staged r ["<root>", "<traces-dir>"] fun a => .search a[0] a[1]
  | .explain => [⟨t.name, ["[<kind>]"], [], none⟩]
where
  reads (args : List String) (flags : List Flag) (build : Vector String args.length → Given → Option Command) : Word :=
    ⟨t.name, args, flags, some build⟩
  staged (r : Staged.Tag) (args : List String) (s : Vector String args.length → Staged) : Word :=
    ⟨r.name, args, [.model, .only, .jobs], some fun a g => (.staged (s a) · g.opts) <$> g.model⟩

/-- Every command's words, in the commands' order. -/
def words : List Word := Command.Tag.all.flatMap (·.words)

def usage : String :=
  "usage: " ++ " | ".intercalate (words.map fun w => " ".intercalate (w.name :: w.args ++ w.flags.map (·.usage)))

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
  | ["explain"] => some (.explain none)
  | ["explain", kind] => some (.explain (some kind))
  | word :: rest => do
    let w ← words.find? (·.name == word)
    let build ← w.build
    let args := rest.take w.args.length
    if args.any isFlag then none
    let g ← Given.parse w.flags (rest.drop w.args.length)
    if h : args.length = w.args.length then
      build ⟨args.toArray, by simpa using h⟩ g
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
