import Tazuna.Commands

/-! Writes what is made from the tables of the engine to the standard output, for `scripts/check` to compare:

    tables launcher    gleam/src/tazuna/internal/agreed.gleam
    tables kinds       the table of the kinds of lines, for the documents
    tables trace       the table of the lines of a trace, for the documents
    tables commands    what a command line may be, for the documents -/

open Tazuna Tazuna.Kinds Tazuna.CommandLine Tazuna.Say

/-! ## The launcher's lines -/

/-- A line that the launcher prints itself. What it fills in stands here as a text or a number that is found again. -/
structure Own where
  /-- what the Gleam function is called -/
  name : String
  /-- each with its type and what stands for it -/
  fills : List (String × String × String)
  line : OutputLine

private def message : String × String × String := ("message", "String", "\"MESSAGE\"")

def owns : List Own := [
  ⟨"unread_syntax", [("file", "String", "\"FILE\""), ("line", "Int", "1111"), ("column", "Int", "2222"), message],
    ⟨.unreadSyntax, "file" .= "FILE", "line" .= 1111, "column" .= 2222, "message" .= "MESSAGE", ()⟩⟩,
  ⟨"build_failed", [], ⟨.buildFailed, ()⟩⟩,
  ⟨"arguments", [message], Lines.arguments "MESSAGE"⟩,
  ⟨"system", [message], Lines.system "MESSAGE"⟩,
  ⟨"internal", [message], Lines.internal "MESSAGE"⟩]

def gleamText (s : String) : String := "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""

/-- The line's text as Gleam puts it together. -/
def pieces : String → List (String × String × String) → List String
  | text, [] => [gleamText text]
  | text, (name, type, mark) :: rest => match text.splitOn mark with
    | [before, after] => gleamText before :: (if type == "Int" then s!"int.to_string({name})" else s!"json({name})") :: pieces after rest
    | _ => [s!"{name} is not in {text}"]

def Own.function (o : Own) : String :=
  let args := ", ".intercalate (o.fills.map fun (name, type, _) => s!"{name} {name}: {type}")
  s!"pub fn {o.name}({args}) -> Line \{\n  Line({(info o.line.kind).exit.code}, {" <> ".intercalate (pieces o.line.json.text o.fills)})\n}\n"

def launcher : String := "//// What the launcher and the engine agree on, as the engine has it.
////
//// Made by `tables launcher` in lean/. Do not edit.

import gleam/int
import tazuna/internal/syntax.{json}

/// A line that the launcher prints itself, with the exit code of a run whose
/// worst line it is.
pub opaque type Line {
  Line(exit: Int, text: String)
}

pub fn exit(line: Line) -> Int {
  line.exit
}

pub fn text(line: Line) -> String {
  line.text
}

" ++ "\n".intercalate (owns.map Own.function) ++ s!"
/// Before a command line: the engine prints its version and the root module
/// that the line speaks of, empty where it speaks of none.
pub const ask_flag = {gleamText askFlag}

/// Before a command line about a spec, with the path of the spec's program.
pub const program_flag = {gleamText programFlag}

/// After that path: the end of the standard input says that the launcher is
/// gone.
pub const watch_flag = {gleamText watchFlag}

/// The codes that the engine ends with.
pub const exit_codes = [{", ".intercalate (Exit.all.map fun e => toString e.code)}]

/// The longest path that each system opens, with the working directory: in
/// UTF-16 units on Windows, in bytes elsewhere.
pub const windows_path_limit = {Dir.limits.windows}

pub const macos_path_limit = {Dir.limits.macos}

pub const other_path_limit = {Dir.limits.other}

/// The longest name of a file, in bytes of UTF-8.
pub const name_limit = {Dir.limits.name}

/// How many hex digits of a digest name a file.
pub const digest_length = {Dir.digestDigits}

/// How many random hex digits name a file that is not whole yet.
pub const claim_length = {Dir.claimLength}

pub const program_suffix = {gleamText Dir.programSuffix}

pub fn path_too_long(path: String) -> String \{
  {" <> path <> ".intercalate (((Dir.pathTooLong "PATH").splitOn "PATH").map gleamText)}
}
"

/-! ## The documents' tables -/

def kindsTable : List String :=
  let cell (s : String) : String := s.replace "|" "\\|"
  ["| Kind | Exit code | About | What it claims | What to do next |", "| --- | --- | --- | --- | --- |"] ++
  Kinds.all.map (fun k =>
    let i := info k
    s!"| `{i.name}` | {i.exit.code} | {i.about.name} | {cell i.claims} | {cell i.next} |") ++
  Kinds.all.flatMap fun k => match k with
    | .refused .. => []
    | k => ["", s!"## `{(info k).name}`", ""] ++
      (if (info k).fields.isEmpty then ["It has no fields but `kind`."] else
        ["| Field | What it says |", "| --- | --- |"] ++
          (info k).fields.flatMap fun (p : Say.Part) => p.fields.map fun (name, about) => s!"| `{name}` | {cell about} |")

/-- What a command line may be. -/
def commandsTable : List String := ["```text"] ++ CommandLine.commands.map (·.usage) ++ ["```"]

/-! ## The texts that `explain` prints -/

/-- What stands between backticks. -/
def ticked (s : String) : List String :=
  ((s.splitOn "`").zipIdx.filter (·.2 % 2 == 1)).map (·.1)

/-- Names that the texts take from the specs' language, from a trace, from what a field may hold, and from the file
system. -/
def elsewhere : List String :=
  ["late_by", "can_keep", "always", "values", "spec", "--model", "sent", "id", "true", "outputs", "notDue", "notPossible",
   "examples/generated", "gleam build"]

/-- The names in a kind's texts, but for what they say of a place in the spec's Gleam, that name no field of it, no kind, no command and nothing `elsewhere`. -/
def unknownNames : Kind → List String
  | .refused .. => []
  | k =>
  let i := info k
  let fields := i.fields.flatMap fun (p : Say.Part) => p.fields.map (·.1)
  let known := fields ++ fields.flatMap (·.splitOn ".") ++ Kinds.all.map (info · |>.name) ++
    CommandLine.commands.map (·.name) ++ elsewhere
  ((i.claims :: i.next :: i.fields.flatMap fun (p : Say.Part) => p.fields.map (·.2)).flatMap ticked).filter (!known.contains ·)

#guard Kinds.all.flatMap unknownNames == []

def main (args : List String) : IO UInt32 := do
  match args with
  | ["launcher"] => IO.print launcher
  | ["kinds"] => for l in kindsTable do IO.println l
  | ["trace"] => for l in Trace.table do IO.println l
  | ["commands"] => for l in commandsTable do IO.println l
  | _ => IO.eprintln "tables launcher | kinds | trace | commands"; return 2
  return 0
