import Tazuna.Enum

namespace Tazuna.Cli

/-- A flag a command takes: `--update` alone, the others with a value. -/
inductive Flag where
  | update
  | model
  | only
  | jobs
deriving DecidableEq

def Flag.usage : Flag → String
  | .update => "[--update]"
  | .model => "[--model <name>]"
  | .only => "[--only <prefix>]"
  | .jobs => "[--jobs <n>]"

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

/-- What the engine is asked to do. A command that reads a spec takes the spec's root module first, and the launcher,
which converts that module to the IR, adds `--ir <path>` last; it hands every other command line on as it is. -/
inductive Command where
  | check (root ir : String)
  | test (root : String) (update : Bool) (ir : String)
  | verify (root dir : String) (model : Option String) (ir : String)
  | prove (root : String) (opts : Options) (ir : String)
  | explore (root dir : String) (opts : Options) (ir : String)
  | search (root dir : String) (opts : Options) (ir : String)
  | explain (kind : Option String)
  /-- The empty command line, which prints the engine's version. -/
  | version

-- In the type's own namespace, so the instance it derives is named apart from other modules' tags.
namespace Command
ctor_tags Command
end Command

/-- The words a command takes after its name, as the usage line writes them: the spec's root module first, for a
command that reads a spec. -/
def Command.Tag.args : Command.Tag → List String
  | .check | .test | .prove => ["<root>"]
  | .verify | .explore | .search => ["<root>", "<traces-dir>"]
  | .explain => ["[<kind>]"]
  | .version => []

def Command.Tag.flags : Command.Tag → List Flag
  | .check | .explain | .version => []
  | .test => [.update]
  | .verify => [.model]
  | .prove | .explore | .search => [.model, .only, .jobs]

def Command.Tag.readsSpec : Command.Tag → Bool
  | .explain | .version => false
  | _ => true

/-- The command named by a command line's first word: every command but `version`, which is the empty line. -/
def Command.Tag.named : List Command.Tag := Command.Tag.all.filter (· != .version)

/-- The commands that read a spec, whose root module the launcher converts to the IR. -/
def rootCommands : List String := (Command.Tag.all.filter (·.readsSpec)).map (·.name)

def usage : String :=
  "usage: " ++ " | ".intercalate (Command.Tag.named.map fun t =>
    " ".intercalate (t.name :: t.args ++ t.flags.map (·.usage)))

/-- The flags of `allowed` the words give, each once, up to `--ir <path>`, which ends the command line. -/
def Flags.parse (allowed : List Flag) : List String → Option (Flags × String) :=
  go {} []
where
  go (f : Flags) (seen : List Flag) : List String → Option (Flags × String)
    | ["--ir", path] => some (f, path)
    | "--update" :: rest => take seen .update >>= fun seen => go { f with update := true } seen rest
    | "--model" :: m :: rest => take seen .model >>= fun seen => go { f with opts.model := some m } seen rest
    | "--only" :: p :: rest => take seen .only >>= fun seen => go { f with opts.only := some p } seen rest
    | "--jobs" :: n :: rest => n.toNat?.bind fun j =>
      if h : 0 < j then take seen .jobs >>= fun seen => go { f with opts.jobs := ⟨j, h⟩ } seen rest else none
    | _ => none
  /-- The flags given so far with `flag`, where the command takes it and it was not given yet. -/
  take (seen : List Flag) (flag : Flag) : Option (List Flag) :=
    if allowed.contains flag && !seen.contains flag then some (flag :: seen) else none

/-- The command a command line names, read once: its name, its words, and its flags up to `--ir <path>`. -/
def Command.parse : List String → Option Command
  | [] => some .version
  | ["explain"] => some (.explain none)
  | ["explain", kind] => some (.explain (some kind))
  | word :: rest => do
    let t ← Command.Tag.named.find? fun t => t.readsSpec && t.name == word
    let (f, ir) ← Flags.parse t.flags (rest.drop t.args.length)
    match t, rest.take t.args.length with
    | .check, [root] => some (.check root ir)
    | .test, [root] => some (.test root f.update ir)
    | .verify, [root, dir] => some (.verify root dir f.opts.model ir)
    | .prove, [root] => some (.prove root f.opts ir)
    | .explore, [root, dir] => some (.explore root dir f.opts ir)
    | .search, [root, dir] => some (.search root dir f.opts ir)
    | _, _ => none

end Tazuna.Cli
