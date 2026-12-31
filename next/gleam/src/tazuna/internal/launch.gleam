//// `gleam run -m tazuna -- <command>`: builds the project, reads the spec's
//// modules and hands them to the engine, whose lines it passes on. It knows no
//// word of the language that specs are written in: what a command line and a
//// spec mean, the engine says.

import gleam/bit_array
import gleam/int
import gleam/io
import gleam/list
import gleam/option.{None, Some}
import gleam/result
import gleam/string
import simplifile
import tazuna/internal/agreed.{type Line}
import tazuna/internal/digest
import tazuna/internal/dir
import tazuna/internal/engine
import tazuna/internal/project
import tazuna/internal/syntax

pub fn main() -> Nil {
  exit_on_sigterm()
  unicode_stdout()
  exit(run(argv()))
}

fn run(args: List(String)) -> Int {
  case guard(fn() { engine.find(args) }) {
    Error(crash) -> crashed(crash)
    Ok(Error(message)) -> print([agreed.system(message)])
    Ok(Ok(engine.Engine(path, None))) -> start(path, args)
    Ok(Ok(engine.Engine(path, Some(root)))) -> on_spec(path, args, root)
  }
}

/// What a crash of the launcher itself is told as.
fn crashed(reason: String) -> Int {
  print([agreed.internal("the launcher crashed: " <> reason)])
}

fn on_spec(engine: String, args: List(String), root: String) -> Int {
  let find = project.find(["src"])
  let path = "src/" <> root <> ".gleam"
  case simplifile.is_file(path), simplifile.is_file("gleam.toml") {
    _, Ok(False) | _, Error(_) ->
      print([
        agreed.arguments(
          "There is no gleam.toml here. Run tazuna in the directory of the Gleam project with the spec.",
        ),
      ])
    Ok(True), _ ->
      // Whether it is Gleam at all, Gleam says best.
      case gleam_build() {
        Error(message) ->
          print([agreed.system("could not run gleam build: " <> message)])
        Ok(0) ->
          case guard(fn() { syntax.read(find, root) }) {
            Error(crash) -> crashed(crash)
            Ok(Error(findings)) -> print(list.map(findings, finding))
            Ok(Ok(program)) -> hand_over(engine, args, root, program)
          }
        Ok(_) -> print([agreed.build_failed()])
      }
    _, _ ->
      print([
        agreed.arguments(
          "There is no module `"
          <> root
          <> "`: "
          <> path
          <> " is not there. Name the module with the function `spec`, without `src/` and `.gleam`.",
        ),
      ])
  }
}

fn hand_over(
  engine: String,
  args: List(String),
  root: String,
  program: String,
) -> Int {
  let names = program_file(root)
  let bits = bit_array.from_string(program)
  case dir.write(dir.Build, names, bits, executable: False) {
    Error(message) -> print([agreed.system(message)])
    Ok(Nil) ->
      start(engine, [
        agreed.program_flag,
        dir.path(dir.Build, names),
        agreed.watch_flag,
        ..args
      ])
  }
}

/// The names, below `Build`, of the program of the spec in this module: made
/// of a digest, so they are of one length however long the module's name is.
pub fn program_file(root: String) -> List(String) {
  [
    string.slice(
      digest.sha256(bit_array.from_string(root)),
      0,
      agreed.digest_length,
    )
    <> agreed.program_suffix,
  ]
}

/// A module that the parser does not read, though Gleam built it.
fn finding(f: syntax.Finding) -> Line {
  case f {
    syntax.Unread(path, at) -> {
      let #(line, column) =
        simplifile.read(path)
        |> result.map(place(_, at))
        |> result.unwrap(#(1, 1))
      agreed.unread_syntax(
        path,
        line,
        column,
        "tazuna's parser does not read this code, though Gleam does. Write it in another way, as older Gleam takes it.",
      )
    }
    syntax.Misread(path) ->
      agreed.internal(
        "tazuna read " <> path <> " as something else than it says",
      )
  }
}

/// The line and the character in it where this byte is, both from 1 on.
pub fn place(text: String, byte: Int) -> #(Int, Int) {
  let before =
    bit_array.from_string(text)
    |> bit_array.slice(0, byte)
    |> result.try(bit_array.to_string)
    |> result.unwrap("")
  let lines = string.split(before, "\n")
  let last = result.unwrap(list.last(lines), "")
  #(list.length(lines), list.length(string.to_utf_codepoints(last)) + 1)
}

/// `unfinished`: the engine stopped in the middle of a line, which went to the
/// standard error output.
type Ended {
  Ended(status: Int, lines: Int, unfinished: Bool)
}

fn start(path: String, args: List(String)) -> Int {
  case guard(fn() { spawn(path, args) }) {
    Error(crash) -> crashed(crash)
    Ok(Error(message)) ->
      print([agreed.system("could not run " <> path <> ": " <> message)])
    Ok(Ok(Ended(status, lines, unfinished))) ->
      case
        !unfinished && lines > 0 && list.contains(agreed.exit_codes, status)
      {
        True -> status
        // It was killed, or it crashed.
        False ->
          print([
            agreed.internal(
              "the engine stopped "
              <> case unfinished, lines {
                True, _ -> "in the middle of a line"
                False, 0 -> "before it printed a line"
                False, _ -> "before it was done"
              }
              <> ", with exit status "
              <> int.to_string(status),
            ),
          ])
      }
  }
}

fn print(lines: List(Line)) -> Int {
  list.each(lines, fn(l) { io.println(agreed.text(l)) })
  // Of the lines that the launcher prints together, the worst is the highest.
  list.fold(lines, 0, fn(worst, l) { int.max(worst, agreed.exit(l)) })
}

@external(erlang, "tazuna_launch_ffi", "exit_on_sigterm")
fn exit_on_sigterm() -> Nil

@external(erlang, "tazuna_launch_ffi", "unicode_stdout")
fn unicode_stdout() -> Nil

@external(erlang, "tazuna_launch_ffi", "argv")
fn argv() -> List(String)

@external(erlang, "tazuna_launch_ffi", "gleam_build")
fn gleam_build() -> Result(Int, String)

@external(erlang, "tazuna_launch_ffi", "spawn")
fn spawn(path: String, args: List(String)) -> Result(Ended, String)

@external(erlang, "tazuna_launch_ffi", "guard")
fn guard(f: fn() -> a) -> Result(a, String)

@external(erlang, "tazuna_launch_ffi", "exit")
fn exit(code: Int) -> Nil
