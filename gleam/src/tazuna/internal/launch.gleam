import gleam/bit_array
import gleam/int
import gleam/io
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/result
import simplifile
import tazuna/internal/convert
import tazuna/internal/dir
import tazuna/internal/engine
import tazuna/internal/ir
import tazuna/internal/kind
import tazuna/internal/launcher_line
import tazuna/internal/protocol
import tazuna/internal/spec_source.{type Finding, type Source, Source}

pub fn main() -> Nil {
  unicode_stdout()
  exit(run(argv()))
}

/// The engine reads the whole command line first, before anything is built,
/// so a line no command takes judges no spec. A line that reads a spec has
/// its root module converted next; the engine answers every other line,
/// and its usage errors, itself.
fn run(args: List(String)) -> Int {
  case engine.version() {
    Error(message) -> system(message)
    Ok(version) ->
      case guard(fn() { engine.locate(version) }) {
        Error(reason) -> launcher_crash(reason)
        Ok(Error(message)) -> system(message)
        Ok(Ok(path)) ->
          case engine.root(path, args) {
            Error(message) -> system(message)
            Ok(Some(root)) -> check(path, version, args, root)
            Ok(None) -> run_engine(path, args)
          }
      }
  }
}

fn check(
  engine: String,
  version: String,
  args: List(String),
  root: String,
) -> Int {
  let path = "src/" <> root <> ".gleam"
  case simplifile.is_file(path) {
    // Gleam owns Gleam's rules, so the converter reads only a package that
    // builds; on a failure, Gleam's errors are the report.
    Ok(True) ->
      case gleam_build() {
        Ok(0) -> convert_and_run(engine, version, args, root)
        Ok(_) ->
          print(launcher_line.build(kind.Failed), kind.Build(kind.Failed))
        Error(message) -> system("could not run gleam build: " <> message)
      }
    _ -> usage(kind.Arguments, "There is no root module " <> path <> ".")
  }
}

fn convert_and_run(
  engine: String,
  version: String,
  args: List(String),
  root: String,
) -> Int {
  case
    guard(fn() {
      convert.convert(source, root)
      |> result.map(convert.ir_text(_, version))
    })
  {
    Error(reason) ->
      print(
        launcher_line.internal(
          kind.InternalError,
          "the converter crashed: " <> reason,
        ),
        kind.Internal(kind.InternalError),
      )
    Ok(Error(convert.NoRootSpec(message))) -> usage(kind.Arguments, message)
    Ok(Error(convert.Findings(findings))) -> {
      list.each(findings, fn(f) { io.println(finding_line(f)) })
      kind.exit_code(
        list.map(findings, fn(f) { spec_source.line_kind(f.kind) }),
      )
    }
    Ok(Ok(text)) -> {
      let names = dir.ir(root)
      case
        dir.write(
          dir.Build,
          names,
          bit_array.from_string(text),
          executable: False,
        )
      {
        Ok(Nil) ->
          run_engine(engine, [
            protocol.ir_flag,
            dir.path(dir.Build, names),
            ..args
          ])
        Error(message) -> system(message)
      }
    }
  }
}

fn source(module: String) -> Result(Source, Nil) {
  let path = "src/" <> module <> ".gleam"
  simplifile.read(path)
  |> result.map(Source(module, path, _))
  |> result.replace_error(Nil)
}

fn run_engine(path: String, args: List(String)) -> Int {
  case guard(fn() { spawn(path, args) }) {
    Error(reason) -> launcher_crash(reason)
    Ok(Error(message)) -> system("could not run " <> path <> ": " <> message)
    Ok(Ok(ended)) -> engine_exit(ended)
  }
}

fn launcher_crash(reason: String) -> Int {
  engine_bug(
    "the launcher crashed while fetching or running the engine: " <> reason,
  )
}

/// How the engine's process ended: its exit status, how many whole lines it
/// printed, and whether it stopped in the middle of a line, which the
/// launcher sent to standard error.
type Ended {
  Ended(status: Int, lines: Int, unfinished: Bool)
}

/// The engine's exit status where it printed only whole lines, at least one,
/// and exited with a code some kind gives. Otherwise it crashed or was killed, such as
/// by an abort (134) or a segmentation fault (139), and one `Internal.error`
/// line says so, so a run still prints only lines and exits by the worst.
fn engine_exit(ended: Ended) -> Int {
  let Ended(status, lines, unfinished) = ended
  let status_text = "exit status " <> int.to_string(status)
  case unfinished, lines, list.contains(protocol.exit_codes, status) {
    False, n, True if n > 0 -> status
    True, _, _ ->
      engine_bug(
        "the engine stopped in the middle of a line, with "
        <> status_text
        <> "; the unfinished line is on standard error",
      )
    False, 0, _ ->
      engine_bug(
        "the engine stopped with " <> status_text <> " and printed no line",
      )
    False, _, _ ->
      engine_bug(
        "the engine stopped with "
        <> status_text
        <> ", which no kind of line exits with",
      )
  }
}

/// Prints the line of the kind `k` and gives the exit code it ends with.
fn print(text: String, k: kind.Kind) -> Int {
  io.println(text)
  kind.exit_code([k])
}

fn usage(k: kind.Usage, message: String) -> Int {
  print(launcher_line.usage(k, message), kind.Usage(k))
}

fn system(message: String) -> Int {
  print(
    launcher_line.system(kind.SystemError, message),
    kind.System(kind.SystemError),
  )
}

fn engine_bug(message: String) -> Int {
  print(
    launcher_line.internal(kind.InternalError, message),
    kind.Internal(kind.InternalError),
  )
}

pub fn finding_line(f: Finding) -> String {
  case f.kind {
    spec_source.Refused(r, at) ->
      launcher_line.restricted(r, f.file, at.line, at.col, f.message)
    spec_source.ConverterBug(at) ->
      launcher_line.internal(
        kind.InternalError,
        placed_message(f.file, at, f.message),
      )
  }
}

/// A message that starts with the spec place it is about, as the engine
/// writes one.
fn placed_message(file: String, at: Option(ir.At), message: String) -> String {
  case at {
    Some(at) ->
      file
      <> ":"
      <> int.to_string(at.line)
      <> ":"
      <> int.to_string(at.col)
      <> ": "
      <> message
    None -> file <> ":" <> message
  }
}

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
