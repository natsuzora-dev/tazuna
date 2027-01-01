//// What the launcher and the engine agree on, as the engine has it.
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

pub fn unread_syntax(
  file file: String,
  line line: Int,
  column column: Int,
  message message: String,
) -> Line {
  Line(
    1,
    "{\"kind\":\"Restricted.unreadSyntax\",\"file\":"
      <> json(file)
      <> ",\"line\":"
      <> int.to_string(line)
      <> ",\"column\":"
      <> int.to_string(column)
      <> ",\"message\":"
      <> json(message)
      <> "}",
  )
}

pub fn build_failed() -> Line {
  Line(1, "{\"kind\":\"Build.failed\"}")
}

pub fn arguments(message message: String) -> Line {
  Line(3, "{\"kind\":\"Usage.arguments\",\"message\":" <> json(message) <> "}")
}

pub fn system(message message: String) -> Line {
  Line(3, "{\"kind\":\"System.error\",\"message\":" <> json(message) <> "}")
}

pub fn internal(message message: String) -> Line {
  Line(4, "{\"kind\":\"Internal.error\",\"message\":" <> json(message) <> "}")
}

/// Before a command line: the engine prints its version and the root module
/// that the line speaks of, empty where it speaks of none.
pub const ask_flag = "--ask"

/// Before a command line about a spec, with the path of the spec's program.
pub const program_flag = "--program"

/// Before all else: the end of the standard input says that the launcher is
/// gone, and after `end_line` the engine waits for a byte there.
pub const watch_flag = "--watch-stdin"

/// After the last line that the engine prints.
pub const end_line = "--end"

/// The codes that the engine ends with.
pub const exit_codes = [0, 1, 2, 3, 4]

/// The longest path that each system opens, with the working directory: in
/// UTF-16 units on Windows, in bytes elsewhere.
pub const windows_path_limit = 259

pub const macos_path_limit = 1023

pub const other_path_limit = 4095

/// The longest name of a file, in bytes of UTF-8.
pub const name_limit = 255

/// How many hex digits name a program.
pub const digest_length = 32

/// How many random hex digits name a file that is not whole yet.
pub const claim_length = 16

pub const program_suffix = ".json"

pub fn path_too_long(path: String) -> String {
  "path too long: "
  <> path
  <> ", which with the working directory passes this system's limit for a path, or has a name longer than 255 bytes, so tazuna writes nothing there"
}
