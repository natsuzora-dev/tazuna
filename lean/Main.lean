import Tazuna.Cli.Verify
import Tazuna.Cli.Final
import Tazuna.Cli.Explain
import Tazuna.Version

namespace Tazuna.Cli

/-- Runs a command; one that reads a spec reads the IR at `ir`, which the launcher passes it, and no other. -/
def Command.run : Command → Option String → CliM Unit
  | .check root, some ir => CheckedRoot.run root ir Tazuna.Cli.check
  | .test root update, some ir => CheckedRoot.run root ir (Tazuna.Cli.test root update)
  | .verify root dir model, some ir => CheckedRoot.run root ir (Tazuna.Cli.verify root dir model)
  | .staged s opts, some ir => CheckedRoot.run s.root ir (Tazuna.Cli.staged s opts)
  | .explain kind, none => Tazuna.Cli.explain kind
  | c, _ => internal s!"the launcher passes {irFlag} <path> to a command that reads a spec, and to no other; it did not for {c.tag.name}"

/-- The line a command line no command takes prints. -/
def badLine (args : List String) : CliM Unit :=
  emit (LineOf.usage .arguments (match args with
    | word :: _ =>
      if words.any (·.name == word) then usage
      else s!"no command is named {word}; {usage}"
    | [] => usage))

/-- What the engine is run for: its version, the root module a command line reads, or the command line. -/
def engine (args : List String) : CliM Unit :=
  if args == [versionFlag] then IO.println Tazuna.version
  else match args with
    | flag :: ir :: rest' => if flag == irFlag then line (some ir) rest' else other
    | _ => other
where
  line (ir : Option String) (args : List String) : CliM Unit :=
    match Command.parse args with
    | some c => c.run ir
    | none => badLine args
  other : CliM Unit :=
    match args with
    | flag :: rest =>
      if flag == parseFlag then
        match Command.parse rest with
        -- Empty for a line that reads no spec, which the launcher hands on as it is.
        | some c => IO.println (match c.root with | some root => root | none => "")
        | none => badLine rest
      else line none args
    | [] => line none []

end Tazuna.Cli

def main (args : List String) : IO Unit := Tazuna.Cli.CliM.exit (Tazuna.Cli.engine args)
