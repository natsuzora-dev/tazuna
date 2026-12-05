import gleam/io
import gleam/list
import gleam/option.{None, Some}
import gleam/result
import gleam/string
import simplifile
import tazuna/internal/convert
import tazuna/internal/engine
import tazuna/internal/json
import tazuna/internal/kind
import tazuna/internal/protocol
import tazuna/internal/spec_source.{type Finding, type Source, Source}

pub fn main() -> Nil {
  unicode_stdout()
  exit(case guard(fn() { run(argv()) }) {
    Ok(code) -> code
    Error(reason) ->
      fail(kind.Internal(kind.Convert), "the converter crashed: " <> reason)
  })
}

/// A command that takes a root module is converted first; the engine owns
/// every other command line, and its usage errors.
fn run(args: List(String)) -> Int {
  case args {
    [command, root, ..] ->
      case list.contains(protocol.root_commands, command) {
        True -> check(args, root)
        False -> run_engine(args)
      }
    _ -> run_engine(args)
  }
}

fn check(args: List(String), root: String) -> Int {
  let path = "src/" <> root <> ".gleam"
  case simplifile.is_file(path) {
    // Gleam owns Gleam's rules, so the converter reads only a package that
    // builds; on a failure, Gleam's errors are the report.
    Ok(True) ->
      case gleam_build() {
        Ok(0) -> convert_and_run(args, root)
        Ok(_) -> {
          let stop = kind.Build(kind.Failed)
          io.println(line(stop, []))
          kind.exit_code([stop])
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

fn convert_and_run(args: List(String), root: String) -> Int {
  case convert.convert(source, root) {
    Error(findings) -> {
      list.each(findings, fn(f) { io.println(finding_line(f)) })
      kind.exit_code(list.map(findings, fn(f) { f.kind }))
    }
    Ok(program) -> {
      let ir = "build/tazuna/" <> root <> ".ir.json"
      case write(ir, convert.ir_text(program)) {
        Ok(Nil) -> run_engine(list.append(args, ["--ir", ir]))
        Error(e) ->
          fail(
            kind.Usage(kind.System),
            "could not write " <> ir <> ": " <> simplifile.describe_error(e),
          )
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

fn write(path: String, text: String) -> Result(Nil, simplifile.FileError) {
  let parts = string.split(path, "/")
  let dir = list.take(parts, list.length(parts) - 1) |> string.join("/")
  case simplifile.create_directory_all(dir) {
    Ok(Nil) -> simplifile.write(path, text)
    Error(e) -> Error(e)
  }
}

fn run_engine(args: List(String)) -> Int {
  case engine.locate() {
    Error(message) -> fail(kind.Usage(kind.System), message)
    Ok(path) ->
      case spawn(path, args) {
        Ok(code) -> code
        Error(message) ->
          fail(
            kind.Usage(kind.System),
            "could not run " <> path <> ": " <> message,
          )
      }
  }
}

fn fail(k: kind.Kind, message: String) -> Int {
  io.println(line(k, [#("message", json.Str(message))]))
  kind.exit_code([k])
}

pub fn finding_line(f: Finding) -> String {
  let at = case f.at {
    Some(at) -> [#("line", json.Int(at.line)), #("col", json.Int(at.col))]
    None -> []
  }
  line(
    f.kind,
    list.flatten([
      [#("file", json.Str(f.file))],
      at,
      [#("message", json.Str(f.message))],
    ]),
  )
}

/// Every line the launcher prints: its kind, then the fields `explain` names
/// for the kind.
fn line(k: kind.Kind, fields: List(#(String, json.Json))) -> String {
  json.encode(json.Object([#("kind", json.Str(kind.name(k))), ..fields]))
}

@external(erlang, "tazuna_launch_ffi", "unicode_stdout")
fn unicode_stdout() -> Nil

@external(erlang, "tazuna_launch_ffi", "argv")
fn argv() -> List(String)

@external(erlang, "tazuna_launch_ffi", "gleam_build")
fn gleam_build() -> Result(Int, String)

@external(erlang, "tazuna_launch_ffi", "spawn")
fn spawn(path: String, args: List(String)) -> Result(Int, String)

@external(erlang, "tazuna_launch_ffi", "guard")
fn guard(f: fn() -> Int) -> Result(Int, String)

@external(erlang, "tazuna_launch_ffi", "exit")
fn exit(code: Int) -> Nil
