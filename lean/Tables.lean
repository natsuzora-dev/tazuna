import Tazuna.Commands

/-! Writes what is made from the tables of the engine to the standard output, for `scripts/check` to compare:

    tables launcher    gleam/src/tazuna/internal/agreed.gleam
    tables kinds       the table of the kinds of lines, for the documents
    tables trace       the table of the lines of a trace, for the documents
    tables commands    what a command line may be, for the documents -/

open Tazuna Tazuna.Kinds Tazuna.CommandLine Tazuna.Say

structure Own where
  name : String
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

/// Before all else: the end of the standard input says that the launcher is
/// gone, and after `end_line` the engine waits for a byte there.
pub const watch_flag = {gleamText watchFlag}

/// After the last line that the engine prints.
pub const end_line = {gleamText endLine}

/// The codes that the engine ends with.
pub const exit_codes = [{", ".intercalate (Exit.all.map fun e => toString e.code)}]

/// The longest path that each system opens, with the working directory: in
/// UTF-16 units on Windows, in bytes elsewhere.
pub const windows_path_limit = {Dir.limits.windows}

pub const macos_path_limit = {Dir.limits.macos}

pub const other_path_limit = {Dir.limits.other}

/// The longest name of a file, in bytes of UTF-8.
pub const name_limit = {Dir.limits.name}

/// How many hex digits name a program.
pub const digest_length = {Dir.digestDigits}

/// How many random hex digits name a file that is not whole yet.
pub const claim_length = {Dir.claimLength}

pub const program_suffix = {gleamText Dir.programSuffix}

pub fn path_too_long(path: String) -> String \{
  {" <> path <> ".intercalate (((Dir.pathTooLong "PATH").splitOn "PATH").map gleamText)}
}
"

def cell (s : String) : String := s.replace "|" "\\|"

/-- The fields of each kind. What a field holds is told once: a later field that holds the same links to the first. -/
def fieldTables : List String := Id.run do
  let mut out := []
  let mut told : List (List (String × String) × String) := []
  for k in Kinds.all do
    if k matches .refused .. then continue
    let name := (info k).name
    let fields := (info k).fields.flatMap fun (p : Say.Part) => p.fields
    out := out ++ ["", s!"## `{name}`", ""] ++
      if fields.isEmpty then ["It has no fields but `kind`."] else ["| Field | What it says |", "| --- | --- |"]
    let mut linked : Option String := none
    for (field, about) in fields do
      if linked.any fun l => field.startsWith (l ++ ".") then continue
      let within := fields.filterMap fun (f, a) => (f.dropPrefix? (field ++ ".")).map (·.toString, a)
      let mut about := about
      if let some first := told.lookup within then
        about := s!"{about}. It has the fields of {first}"
        linked := some field
      else if !within.isEmpty then
        told := (within, s!"[`{field}`](#{(name.replace "." "").toLower})") :: told
      out := out ++ [s!"| `{field}` | {cell about} |"]
  return out

def kindsTable : List String :=
  ["| Kind | Exit code | About | What it claims | What to do next |", "| --- | --- | --- | --- | --- |"] ++
  Kinds.all.map (fun k =>
    let i := info k
    s!"| `{i.name}` | {i.exit.code} | {i.about.name} | {cell i.claims} | {cell ("<br>".intercalate i.next)} |") ++
  fieldTables

def commandsTable : List String := ["```text"] ++ CommandLine.commands.map (·.usage) ++ ["```"]

def ticked (s : String) : List String :=
  ((s.splitOn "`").zipIdx.filter (·.2 % 2 == 1)).map (·.1)

/-- Names that the texts may use and that are no kind, field or command: from the specs' language, a trace, what a field
may hold, and the file system. -/
def elsewhere : List String :=
  ["late_by", "can_keep", "late_by.<timer>", "time_goes_on", "can_keep.<deadline>", "met.<deadline>", "always",
   "values", "spec", "--model", "sent", "id", "true", "outputs", "notDue", "notPossible", "made", "new_id",
   "{\"new\":\"task\"}", "examples/generated", "gleam build"]

def unknownNames : Kind → List String
  | .refused .. => []
  | k =>
  let i := info k
  let fields := i.fields.flatMap fun (p : Say.Part) => p.fields.map (·.1)
  let known := fields ++ fields.flatMap (·.splitOn ".") ++ Kinds.all.map (info · |>.name) ++
    CommandLine.commands.map (·.name) ++ elsewhere
  ((i.claims :: i.next ++ i.fields.flatMap fun (p : Say.Part) => p.fields.map (·.2)).flatMap ticked).filter (!known.contains ·)

#guard Kinds.all.flatMap unknownNames == []

def main (args : List String) : IO UInt32 := do
  match args with
  | ["launcher"] => IO.print launcher
  | ["kinds"] => for l in kindsTable do IO.println l
  | ["trace"] => for l in Trace.table do IO.println l
  | ["commands"] => for l in commandsTable do IO.println l
  | _ => IO.eprintln "tables launcher | kinds | trace | commands"; return 2
  return 0
