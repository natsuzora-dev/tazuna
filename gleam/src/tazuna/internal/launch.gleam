import gleam/bit_array
import gleam/int
import gleam/io
import gleam/list
import gleam/option.{None, Some}
import gleam/result
import simplifile
import tazuna/internal/convert
import tazuna/internal/dir
import tazuna/internal/engine
import tazuna/internal/field
import tazuna/internal/json
import tazuna/internal/kind
import tazuna/internal/protocol
import tazuna/internal/spec_source.{type Finding, type Source, Source}

pub fn main() -> Nil {
  unicode_stdout()
  exit(run(argv()))
}

/// A command that takes a root module is converted first; the engine owns
/// every other command line, and its usage errors.
fn run(args: List(String)) -> Int {
  case engine.version() {
    Error(message) -> fail(kind.Usage(kind.System), message)
    Ok(version) ->
      case args {
        [command, root, ..] ->
          case list.contains(protocol.root_commands, command) {
            True -> check(args, root, version)
            False -> run_engine(args, version)
          }
        _ -> run_engine(args, version)
      }
  }
}

fn check(args: List(String), root: String, version: String) -> Int {
  let path = "src/" <> root <> ".gleam"
  case simplifile.is_file(path) {
    // Gleam owns Gleam's rules, so the converter reads only a package that
    // builds; on a failure, Gleam's errors are the report.
    Ok(True) ->
      case gleam_build() {
        Ok(0) -> convert_and_run(args, root, version)
        Ok(_) -> {
          io.println(build_failed_line())
          kind.exit_code([kind.Build(kind.Failed)])
        }
        Error(message) ->
          fail(
            kind.Usage(kind.System),
            "could not run gleam build: " <> message,
          )
      }
    _ ->
      fail(
        kind.Usage(kind.Arguments),
        "There is no root module " <> path <> ".",
      )
  }
}

fn convert_and_run(args: List(String), root: String, version: String) -> Int {
  case
    guard(fn() {
      convert.convert(source, root)
      |> result.map(convert.ir_text(_, version))
    })
  {
    Error(reason) ->
      fail(kind.Internal(kind.Convert), "the converter crashed: " <> reason)
    Ok(Error(findings)) -> {
      list.each(findings, fn(f) { io.println(finding_line(f)) })
      kind.exit_code(list.map(findings, fn(f) { f.kind }))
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
          run_engine(
            list.append(args, ["--ir", dir.path(dir.Build, names)]),
            version,
          )
        Error(message) -> fail(kind.Usage(kind.System), message)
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

fn run_engine(args: List(String), version: String) -> Int {
  let run = fn() {
    use path <- result.map(engine.locate(version))
    #(path, spawn(path, args))
  }
  case guard(run) {
    Error(reason) ->
      fail(
        kind.Internal(kind.Engine),
        "the launcher crashed while fetching or running the engine: " <> reason,
      )
    Ok(Error(message)) -> fail(kind.Usage(kind.System), message)
    Ok(Ok(#(path, Error(message)))) ->
      fail(kind.Usage(kind.System), "could not run " <> path <> ": " <> message)
    Ok(Ok(#(_, Ok(ended)))) -> engine_exit(ended)
  }
}

/// How the engine's process ended: its exit status, how many whole lines it
/// printed, and whether it stopped in the middle of a line, which the
/// launcher sent to standard error.
type Ended {
  Ended(status: Int, lines: Int, unfinished: Bool)
}

/// The engine's exit status where it printed only whole lines, at least one,
/// and exited with a code some kind gives. Otherwise it crashed or was killed, such as
/// by an abort (134) or a segmentation fault (139), and one `Internal.engine`
/// line says so, so a run still prints only lines and exits by the worst.
fn engine_exit(ended: Ended) -> Int {
  let Ended(status, lines, unfinished) = ended
  let status_text = "exit status " <> int.to_string(status)
  case unfinished, lines, list.contains(protocol.exit_codes, status) {
    False, n, True if n > 0 -> status
    True, _, _ ->
      fail(
        kind.Internal(kind.Engine),
        "the engine stopped in the middle of a line, with "
          <> status_text
          <> "; the unfinished line is on standard error",
      )
    False, 0, _ ->
      fail(
        kind.Internal(kind.Engine),
        "the engine stopped with " <> status_text <> " and printed no line",
      )
    False, _, _ ->
      fail(
        kind.Internal(kind.Engine),
        "the engine stopped with "
          <> status_text
          <> ", which no kind of line exits with",
      )
  }
}

fn fail(k: kind.Kind, message: String) -> Int {
  io.println(stop_line(k, message))
  kind.exit_code([k])
}

pub fn stop_line(k: kind.Kind, message: String) -> String {
  line(k, [field.Message(message)])
}

pub fn build_failed_line() -> String {
  line(kind.Build(kind.Failed), [])
}

pub fn finding_line(f: Finding) -> String {
  let at = case f.at {
    Some(at) -> [field.Line(at.line), field.Col(at.col)]
    None -> []
  }
  line(
    f.kind,
    list.flatten([[field.File(f.file)], at, [field.Message(f.message)]]),
  )
}

/// Every line the launcher prints: its kind, then the fields `explain` names
/// for the kind.
fn line(k: kind.Kind, fields: List(field.Field)) -> String {
  json.encode(
    json.Object([
      #("kind", json.Str(kind.name(k))),
      ..list.map(fields, field.pair)
    ]),
  )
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
