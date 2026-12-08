import glance
import gleam/bit_array
import gleam/int
import gleam/list
import gleam/option.{None}
import gleam/string
import simplifile
import tazuna/internal/dir

/// A fresh user cache directory and, beside it, `outside` with one file, and
/// a link `link` at the write target's root to `outside`.
fn linked() -> #(dir.Target, String) {
  let base = "build/dir_test/" <> int.to_string(int.random(1_000_000_000))
  let target = dir.UserCache(base <> "/cache")
  let assert Ok(Nil) = simplifile.create_directory_all(dir.path(target, []))
  let assert Ok(Nil) = simplifile.create_directory_all(base <> "/outside")
  let assert Ok(Nil) = simplifile.write(base <> "/outside/kept", "kept")
  let assert Ok(Nil) =
    simplifile.create_symlink(
      to: "../../outside",
      from: dir.path(target, ["link"]),
    )
  #(target, base <> "/outside")
}

fn outside_files(outside: String) -> List(#(String, String)) {
  let assert Ok(files) = simplifile.get_files(outside)
  list.map(list.sort(files, string.compare), fn(f) {
    let assert Ok(text) = simplifile.read(f)
    #(f, text)
  })
}

fn text(s: String) -> BitArray {
  bit_array.from_string(s)
}

pub fn a_new_file_through_a_link_is_refused_test() {
  let #(target, outside) = linked()
  let assert Error(message) =
    dir.write(target, ["link", "new"], text("x"), executable: False)
  let assert True = string.contains(message, "is a symbolic link")
  let assert [#(_, "kept")] = outside_files(outside)
}

pub fn a_file_through_a_link_is_not_overwritten_test() {
  let #(target, outside) = linked()
  let assert Error(_) =
    dir.write(target, ["link", "kept"], text("x"), executable: False)
  let assert [#(_, "kept")] = outside_files(outside)
}

pub fn a_link_as_the_file_is_not_replaced_test() {
  let #(target, outside) = linked()
  let assert Error(_) =
    dir.write(target, ["link"], text("x"), executable: False)
  let assert [#(_, "kept")] = outside_files(outside)
}

pub fn a_name_that_climbs_out_is_refused_test() {
  let #(target, outside) = linked()
  let assert Error(message) =
    dir.write(target, ["..", "outside", "kept"], text("x"), executable: False)
  let assert True = string.contains(message, "no file name")
  let assert Error(_) =
    dir.write(target, ["a/../../outside", "kept"], text("x"), executable: False)
  let assert [#(_, "kept")] = outside_files(outside)
}

pub fn a_file_under_the_target_is_written_whole_test() {
  let #(target, _) = linked()
  let assert Ok(Nil) =
    dir.write(target, ["1", "engine"], text("x"), executable: True)
  let assert Ok("x") = simplifile.read(dir.path(target, ["1", "engine"]))
  let assert Ok(Nil) =
    dir.write(target, ["1", "engine"], text("y"), executable: True)
  let assert Ok(["engine"]) = simplifile.read_directory(dir.path(target, ["1"]))
}

const dir_module = "src/tazuna/internal/dir.gleam"

const dir_ffi = "src/tazuna/internal/tazuna_dir_ffi.erl"

const launch_ffi = "src/tazuna/internal/tazuna_launch_ffi.erl"

/// The packages the launcher imports. Of them only simplifile changes files.
const packages = ["gleam", "glance", "simplifile", "tazuna"]

/// What the launcher calls of simplifile outside `dir.gleam`: each only reads.
const simplifile_reads = ["describe_error", "is_file", "read", "read_bits"]

/// The calls to other Erlang modules that the launcher's FFI makes outside
/// `tazuna_dir_ffi.erl`. None changes files: `file:write` takes a device, and
/// only `file:open` makes one of a file; `httpc:request` returns the body
/// instead of streaming it to a file.
const erlang_calls = [
  "application:ensure_all_started", "binary:encode_hex", "crypto:hash",
  "erlang:halt", "erlang:system_info", "file:read_file", "file:write",
  "httpc:request", "init:get_plain_arguments", "io:put_chars", "io:setopts",
  "io_lib:format", "os:find_executable", "os:getenv", "os:getpid", "os:type",
  "public_key:cacerts_get", "public_key:pkix_verify_hostname_match_fun",
  "string:lowercase", "string:split", "unicode:characters_to_binary",
  "unicode:characters_to_list", "zlib:gunzip",
]

/// The launcher changes files only in `dir.gleam` and its FFI: a call that
/// does elsewhere would write past its write targets' checks. The check
/// reads each source by what it can call, not by spelling: simplifile in any
/// import form, Erlang through `@external`, and in Erlang any call to
/// another module or by a name held in a variable. `open_port` starts the
/// two programs the launcher runs, `gleam build` and the engine, whose own
/// writes guarantees.md lists.
pub fn only_dir_changes_files_test() {
  let assert Ok(files) = simplifile.get_files("src")
  let found =
    list.flat_map(files, fn(f) {
      let assert Ok(source) = simplifile.read(f)
      case string.ends_with(f, ".gleam"), string.ends_with(f, ".erl") {
        True, _ -> gleam_changes(f, source)
        _, True if f == dir_ffi -> []
        _, True -> erlang_changes(f, source)
        _, _ -> [f <> ": neither Gleam nor Erlang, so unchecked"]
      }
    })
  let assert [] = found
}

fn gleam_changes(f: String, source: String) -> List(String) {
  let assert Ok(module) = glance.module(source)
  let imports =
    list.flat_map(module.imports, fn(d) {
      let glance.Import(module: m, alias:, unqualified_values: values, ..) =
        d.definition
      let assert [package, ..] = string.split(m, "/")
      list.flatten([
        case list.contains(packages, package) {
          True -> []
          False -> [f <> ": imports " <> m]
        },
        case m == "simplifile" && f != dir_module {
          True if alias != None || values != [] -> [
            f <> ": imports simplifile other than by its name",
          ]
          _ -> []
        },
      ])
    })
  let externals =
    list.flat_map(module.functions, fn(d) {
      list.filter_map(d.attributes, fn(a) {
        case a {
          glance.Attribute("external", [_, glance.String(_, m), ..]) ->
            case m == "tazuna_launch_ffi" || m == "tazuna_dir_ffi" {
              True if m == "tazuna_launch_ffi" || f == dir_module -> Error(Nil)
              _ -> Ok(f <> ": calls Erlang module " <> m)
            }
          _ -> Error(Nil)
        }
      })
    })
  let calls = case f == dir_module {
    True -> []
    False ->
      list.filter_map(qualified(source, "simplifile"), fn(n) {
        case list.contains(simplifile_reads, n) {
          True -> Error(Nil)
          False -> Ok(f <> ": simplifile." <> n)
        }
      })
  }
  list.flatten([imports, externals, calls])
}

/// The names that follow `module.` in the source.
fn qualified(source: String, module: String) -> List(String) {
  let pieces = string.split(source, module)
  list.zip(pieces, list.drop(pieces, 1))
  |> list.filter_map(fn(pair) {
    let #(before, after) = pair
    case ends_in_name(before), string.trim_start(after) {
      False, "." <> rest -> Ok(leading_name(string.trim_start(rest)))
      _, _ -> Error(Nil)
    }
  })
}

fn erlang_changes(f: String, source: String) -> List(String) {
  let pieces = string.split(source, ":")
  let remote =
    list.zip(pieces, list.drop(pieces, 1))
    |> list.filter_map(fn(pair) {
      let #(before, after) = pair
      let function = leading_name(after)
      let call = trailing_name(before) <> ":" <> function
      let is_call = function != "" && string.starts_with(after, function <> "(")
      case is_call && !list.contains(erlang_calls, call) {
        True -> Ok(f <> ": " <> call)
        False -> Error(Nil)
      }
    })
  let local =
    list.filter_map(["apply", "open_port"], fn(function) {
      case list.length(qualified_call(source, function)) {
        0 -> Error(Nil)
        _ if function == "open_port" && f == launch_ffi -> Error(Nil)
        _ -> Ok(f <> ": " <> function)
      }
    })
  list.append(remote, local)
}

/// Each call of the local function `function` in Erlang source.
fn qualified_call(source: String, function: String) -> List(Nil) {
  let pieces = string.split(source, function <> "(")
  list.zip(pieces, list.drop(pieces, 1))
  |> list.filter_map(fn(pair) {
    case ends_in_name(pair.0) || string.ends_with(pair.0, ":") {
      True -> Error(Nil)
      False -> Ok(Nil)
    }
  })
}

const name_chars =
  "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_"

fn name_char(g: String) -> Bool {
  string.length(g) == 1 && string.contains(name_chars, g)
}

fn ends_in_name(s: String) -> Bool {
  case string.last(s) {
    Ok(g) -> name_char(g)
    Error(Nil) -> False
  }
}

fn leading_name(s: String) -> String {
  string.to_graphemes(s) |> list.take_while(name_char) |> string.concat
}

fn trailing_name(s: String) -> String {
  string.to_graphemes(s)
  |> list.reverse
  |> list.take_while(name_char)
  |> list.reverse
  |> string.concat
}
