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

/-- What the engine is asked to do. A command that reads a spec takes the spec's root module first, and the launcher,
which converts that module to the IR, adds `--ir <path>` last; it hands every other command line on as it is. -/
inductive Command where
  | check (root ir : String)
  | test (root : String) (update : Bool) (ir : String)
  | verify (root dir : String) (model : Option String) (ir : String)
  | staged (s : Staged) (opts : Options) (ir : String)
  | explain (kind : Option String)
  /-- `--version`, which prints the engine's version as plain text for the launcher to compare with its own: no line
  of output, since a user never runs the engine. -/
  | version

namespace Command
ctor_tags Command
end Command

/-- A command line's first word, the words after it and the flags it takes, as the usage line writes them. -/
structure Word where
  name : String
  args : List String
  flags : List Flag
  /-- The command a line of the word makes of its words, flags and `--ir <path>`; none for `explain`, which reads no
  spec, so the launcher hands its line on as it is. -/
  build : Option (Vector String args.length → Flags → String → Command)

/-- The words that name the command: one for each but `version`, the empty line, and a staged command's per route. -/
def Command.Tag.words (t : Command.Tag) : List Word :=
  match t with
  | .check => [reads ["<root>"] [] fun a _ ir => .check a[0] ir]
  | .test => [reads ["<root>"] [.update] fun a f ir => .test a[0] f.update ir]
  | .verify => [reads ["<root>", "<traces-dir>"] [.model] fun a f ir => .verify a[0] a[1] f.opts.model ir]
  | .staged => Staged.Tag.all.map fun r => match r with
    | .prove => ⟨r.name, ["<root>"], stageFlags, some fun a f ir => .staged (.prove a[0]) f.opts ir⟩
    | .explore => ⟨r.name, ["<root>", "<traces-dir>"], stageFlags, some fun a f ir => .staged (.explore a[0] a[1]) f.opts ir⟩
    | .search => ⟨r.name, ["<root>", "<traces-dir>"], stageFlags, some fun a f ir => .staged (.search a[0] a[1]) f.opts ir⟩
  | .explain => [⟨t.name, ["[<kind>]"], [], none⟩]
  | .version => []
where
  reads (args : List String) (flags : List Flag) (build : Vector String args.length → Flags → String → Command) : Word :=
    ⟨t.name, args, flags, some build⟩
  stageFlags : List Flag := [.model, .only, .jobs]

/-- Every command's words, in the commands' order. -/
def words : List Word := Command.Tag.all.flatMap (·.words)

/-- The commands that read a spec, whose root module the launcher converts to the IR. -/
def rootCommands : List String := (words.filter (·.build.isSome)).map (·.name)

def usage : String :=
  "usage: " ++ " | ".intercalate (words.map fun w => " ".intercalate (w.name :: w.args ++ w.flags.map (·.usage)))

/-- The flags of `allowed` the words give, each once, up to `--ir <path>`, which ends the command line. -/
def Flags.parse (allowed : List Flag) : List String → Option (Flags × String) :=
  go {} []
where
  go (f : Flags) (seen : List Flag) (words : List String) : Option (Flags × String) :=
    match words with
    | ["--ir", path] => some (f, path)
    | word :: rest => do
      let flag ← allowed.find? (·.spelling == word)
      if seen.contains flag then none
      let ⟨(arg, rest'), _h⟩ ← take flag.takes rest
      go (← f.set flag arg) (flag :: seen) rest'
    | [] => none
  termination_by words.length
  decreasing_by simp only [List.length_cons] at *; omega
  /-- What a flag takes, read off the words after it, with the words left. -/
  take : (t : Takes) → (words : List String) → Option {p : t.Arg × List String // p.2.length ≤ words.length}
    | .nothing, rest => some ⟨((), rest), Nat.le_refl _⟩
    | .value _, arg :: rest => some ⟨(arg, rest), Nat.le_succ _⟩
    | .value _, [] => none

/-- The flag that asks the engine for its version. -/
def versionFlag : String := "--version"

/-- The command a command line names, read once: its name, its words, and its flags up to `--ir <path>`. -/
def Command.parse : List String → Option Command
  | [] => none
  | ["explain"] => some (.explain none)
  | ["explain", kind] => some (.explain (some kind))
  | word :: rest => do
    if word == versionFlag && rest.isEmpty then return .version
    let w ← words.find? (·.name == word)
    let build ← w.build
    let (f, ir) ← Flags.parse w.flags (rest.drop w.args.length)
    if h : (rest.take w.args.length).length = w.args.length then
      some (build ⟨(rest.take w.args.length).toArray, by simpa using h⟩ f ir)
    else none

end Tazuna.Cli
