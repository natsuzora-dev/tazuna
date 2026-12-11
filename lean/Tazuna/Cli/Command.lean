import Tazuna.Enum

namespace Tazuna.Cli

/-- A flag a command takes, written `--` and its name. -/
inductive Flag where
  | update
  | model
  | only
  | jobs
deriving DecidableEq

ctor_names Flag

/-- What a flag takes after it: nothing, or a value the usage line names. -/
inductive Takes where
  | nothing
  | value (name : String)

@[reducible] def Takes.Arg : Takes → Type
  | .nothing => Unit
  | .value _ => String

def Flag.takes : Flag → Takes
  | .update => .nothing
  | .model => .value "<name>"
  | .only => .value "<prefix>"
  | .jobs => .value "<n>"

def Flag.spelling (f : Flag) : String := "--" ++ f.ctorName

def Flag.usage (f : Flag) : String :=
  "[" ++ " ".intercalate (f.spelling :: match f.takes with
    | .nothing => []
    | .value name => [name]) ++ "]"

/-- What prove, explore and search are run with. -/
structure Options where
  model : Option String := none
  only : Option String := none
  /-- The solver questions run at once; 0 would run none, so it is positive. -/
  jobs : { n : Nat // 0 < n } := ⟨4, by decide⟩

/-- The flags a command line gave, each at most once. -/
structure Flags where
  update : Bool := false
  opts : Options := {}

/-- The flags with `flag` given with what it takes; none for a `--jobs` that is no positive number. -/
def Flags.set (f : Flags) : (flag : Flag) → flag.takes.Arg → Option Flags
  | .update, () => some { f with update := true }
  | .model, m => some { f with opts.model := some m }
  | .only, p => some { f with opts.only := some p }
  | .jobs, n => n.toNat?.bind fun j => if h : 0 < j then some { f with opts.jobs := ⟨j, h⟩ } else none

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
  | test (root : String) (update : Bool)
  | verify (root dir : String) (model : Option String)
  | staged (s : Staged) (opts : Options)
  | explain (kind : Option String)

namespace Command
ctor_tags Command
end Command

/-- The root module a command reads; none for `explain`, which reads no spec. -/
def Command.root : Command → Option String
  | .check root | .test root _ | .verify root _ _ => some root
  | .staged s _ => some s.root
  | .explain _ => none

/-- A command line's first word, the words after it and the flags it takes, as the usage line writes them. -/
structure Word where
  name : String
  args : List String
  flags : List Flag
  /-- The command a line of the word makes of its words and flags; none for `explain`, whose `<kind>` may be left out. -/
  build : Option (Vector String args.length → Flags → Command)

/-- The words that name the command: one for each, and a staged command's per route. -/
def Command.Tag.words (t : Command.Tag) : List Word :=
  match t with
  | .check => [reads ["<root>"] [] fun a _ => .check a[0]]
  | .test => [reads ["<root>"] [.update] fun a f => .test a[0] f.update]
  | .verify => [reads ["<root>", "<traces-dir>"] [.model] fun a f => .verify a[0] a[1] f.opts.model]
  | .staged => Staged.Tag.all.map fun r => match r with
    | .prove => ⟨r.name, ["<root>"], stageFlags, some fun a f => .staged (.prove a[0]) f.opts⟩
    | .explore => ⟨r.name, ["<root>", "<traces-dir>"], stageFlags, some fun a f => .staged (.explore a[0] a[1]) f.opts⟩
    | .search => ⟨r.name, ["<root>", "<traces-dir>"], stageFlags, some fun a f => .staged (.search a[0] a[1]) f.opts⟩
  | .explain => [⟨t.name, ["[<kind>]"], [], none⟩]
where
  reads (args : List String) (flags : List Flag) (build : Vector String args.length → Flags → Command) : Word :=
    ⟨t.name, args, flags, some build⟩
  stageFlags : List Flag := [.model, .only, .jobs]

/-- Every command's words, in the commands' order. -/
def words : List Word := Command.Tag.all.flatMap (·.words)

def usage : String :=
  "usage: " ++ " | ".intercalate (words.map fun w => " ".intercalate (w.name :: w.args ++ w.flags.map (·.usage)))

/-- A word that reads as a flag: an argument never starts so, so `prove --jobs` lacks its root. -/
def isFlag (word : String) : Bool := word.startsWith "--"

/-- The flags of `allowed` the words give, each once, with what each takes. -/
def Flags.parse (allowed : List Flag) : List String → Option Flags :=
  go {} []
where
  go (f : Flags) (seen : List Flag) (words : List String) : Option Flags :=
    match words with
    | word :: rest => do
      let flag ← allowed.find? (·.spelling == word)
      if seen.contains flag then none
      let ⟨(arg, rest'), _h⟩ ← take flag.takes rest
      go (← f.set flag arg) (flag :: seen) rest'
    | [] => some f
  termination_by words.length
  decreasing_by simp only [List.length_cons] at *; omega
  /-- What a flag takes, read off the words after it, with the words left. -/
  take : (t : Takes) → (words : List String) → Option {p : t.Arg × List String // p.2.length ≤ words.length}
    | .nothing, rest => some ⟨((), rest), Nat.le_refl _⟩
    | .value _, arg :: rest => some ⟨(arg, rest), Nat.le_succ _⟩
    | .value _, [] => none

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
    let f ← Flags.parse w.flags (rest.drop w.args.length)
    if h : args.length = w.args.length then
      some (build ⟨args.toArray, by simpa using h⟩ f)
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
