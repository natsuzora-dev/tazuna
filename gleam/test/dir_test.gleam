import glance
import gleam/bit_array
import gleam/int
import gleam/list
import gleam/option.{None}
import gleam/string
import simplifile
import tazuna/internal/agreed
import tazuna/internal/dir
import tazuna/internal/launch

/// A fresh user cache directory and, beside it, `outside` with one file, and
/// a link `link` at the write target's root to `outside`.
fn linked() -> #(dir.WriteTarget, String) {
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

/// 100 `あ` are 300 bytes and 100 UTF-16 units: refused on every platform,
/// as Tazuna.Dir refuses it, before any directory is created.
pub fn a_name_past_255_bytes_is_refused_test() {
  let #(target, _) = linked()
  let names = ["new", string.repeat("あ", 100)]
  let assert Error(message) =
    dir.write(target, names, text("x"), executable: False)
  let assert True = message == agreed.path_too_long(dir.path(target, names))
  let assert Ok(False) = simplifile.is_directory(dir.path(target, ["new"]))
}

pub fn a_path_past_the_limit_creates_no_directory_test() {
  let #(target, _) = linked()
  let names = list.append(list.repeat(string.repeat("d", 250), 17), ["file"])
  let assert Error(message) =
    dir.write(target, names, text("x"), executable: False)
  let assert True = message == agreed.path_too_long(dir.path(target, names))
  let assert Ok(False) =
    simplifile.is_directory(dir.path(target, [string.repeat("d", 250)]))
}

/// The part file a file is written through has a name of fixed length, so a
/// file whose name fits is written: one named by the pid and a counter after
/// a 248-character name, the program of a 240-character root module, passed 255.
pub fn a_name_of_250_characters_is_written_test() {
  let #(target, _) = linked()
  let names = [string.repeat("a", 250)]
  let assert Ok(Nil) = dir.write(target, names, text("x"), executable: False)
  let assert Ok("x") = simplifile.read(dir.path(target, names))
}

pub fn the_program_name_is_as_long_for_any_root_test() {
  let assert [short] = launch.program_file("m")
  let assert [long] = launch.program_file(string.repeat("m", 240))
  let assert True = string.length(short) == string.length(long)
  let assert True = short != long
}

const dir_module = "src/tazuna/internal/dir.gleam"

const dir_ffi = "src/tazuna/internal/tazuna_dir_ffi.erl"

const launch_ffi = "src/tazuna/internal/tazuna_launch_ffi.erl"

/// The packages the launcher imports. Of them only simplifile changes files.
const packages = ["gleam", "glance", "simplifile", "tazuna"]

/// What the launcher calls of simplifile outside `dir.gleam`: each only reads.
const simplifile_reads = [
  "describe_error", "is_file", "read", "read_bits", "read_directory",
]

/// The launcher itself, which a spec's modules would import with `tazuna` were
/// it not only named there.
const launcher = #("tazuna@internal@launch", "main", "src/tazuna.gleam")

/// Each function of the launcher's FFI and of Erlang's own, with the one Gleam module that binds
/// it, privately: the programs `spawn`, `capture` and `gleam_build` start and
/// the files `write_new` makes are reached only through that module's checks.
const bindings = [
  #("binary", "match", "src/tazuna/internal/syntax.gleam"),
  #("binary", "replace", "src/tazuna/internal/syntax.gleam"),
  #("tazuna_dir_ffi", "write_new", dir_module),
  #("tazuna_dir_ffi", "random_hex", dir_module),
  #("tazuna_launch_ffi", "sha256_hex", "src/tazuna/internal/digest.gleam"),
  #("tazuna_launch_ffi", "unicode_stdout", "src/tazuna/internal/launch.gleam"),
  #("tazuna_launch_ffi", "exit_on_sigterm", "src/tazuna/internal/launch.gleam"),
  #("tazuna_launch_ffi", "argv", "src/tazuna/internal/launch.gleam"),
  #("tazuna_launch_ffi", "gleam_build", "src/tazuna/internal/launch.gleam"),
  #("tazuna_launch_ffi", "spawn", "src/tazuna/internal/launch.gleam"),
  #("tazuna_launch_ffi", "guard", "src/tazuna/internal/launch.gleam"),
  #("tazuna_launch_ffi", "exit", "src/tazuna/internal/launch.gleam"),
  #("tazuna_launch_ffi", "getenv", "src/tazuna/internal/engine.gleam"),
  #("tazuna_launch_ffi", "capture", "src/tazuna/internal/engine.gleam"),
  #("tazuna_launch_ffi", "system_name", "src/tazuna/internal/system.gleam"),
  #("tazuna_launch_ffi", "version", "src/tazuna/internal/engine.gleam"),
  #("tazuna_launch_ffi", "read_url", "src/tazuna/internal/engine.gleam"),
  #("tazuna_launch_ffi", "gunzip", "src/tazuna/internal/engine.gleam"),
]

/// What the launcher's FFI calls in other modules, as `dir_test_ffi:calls`
/// reads them. None changes files: `file:write` takes a device, and only
/// `file:open` makes one of a file, and `erl_signal_handler` is where Erlang
/// sends a signal anyway. `tazuna_dir_ffi.erl` may also call any of `file`,
/// and the launch FFI `open_port` and `port_close`, which start and end
/// `gleam build` and the engine, whose own writes commands.md lists, and a
/// shell that kills what a dead engine left, and `httpc:request/4` with
/// exactly the HTTP options and options it passes, since an option can make
/// httpc write a file: `{stream, Path}` writes the body to one.
const erlang_calls = [
  "application:ensure_all_started/1", "application:get_key/2",
  "application:load/1", "binary:encode_hex/2", "crypto:hash/2",
  "crypto:strong_rand_bytes/1", "erl_signal_handler:handle_event/2",
  "erlang:atom_to_binary/1", "erlang:error/1", "erlang:get_module_info/1",
  "erlang:get_module_info/2", "erlang:halt/1", "erlang:integer_to_binary/1",
  "erlang:iolist_size/1", "erlang:iolist_to_binary/1", "erlang:port_info/2",
  "erlang:system_info/1", "file:read_file/1", "file:write/2",
  "gen_event:swap_handler/3", "init:get_plain_arguments/0", "io:put_chars/1",
  "io:setopts/2", "io_lib:format/2", "os:find_executable/1", "os:getenv/1",
  "os:getenv/2", "os:type/0", "public_key:cacerts_get/0",
  "public_key:pkix_verify_hostname_match_fun/1", "string:split/2",
  "unicode:characters_to_binary/1", "unicode:characters_to_list/1",
  "zlib:gunzip/1",
]

/// The launcher changes files only in `dir.gleam` and its FFI: a call that
/// does elsewhere would write past its write targets' checks. The check
/// reads each source by what it can call, not by spelling: simplifile in any
/// import form, Erlang through `@external`, and Erlang by the compiler's own
/// reading of it.
pub fn only_dir_changes_files_test() {
  let assert Ok(files) = simplifile.get_files("src")
  let found =
    list.flat_map(files, fn(f) {
      let assert Ok(source) = simplifile.read(f)
      case string.ends_with(f, ".gleam"), string.ends_with(f, ".erl") {
        True, _ -> gleam_changes(f, source)
        _, True -> erlang_changes(f, judged_as: f)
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
      let glance.Function(publicity:, ..) = d.definition
      list.filter_map(d.attributes, fn(a) {
        case a {
          glance.Attribute(
            "external",
            [_, glance.String(_, m), glance.String(_, function)],
          ) ->
            case list.contains(bindings, #(m, function, f)), publicity {
              True, glance.Private -> Error(Nil)
              False, glance.Public if #(m, function, f) == launcher -> Error(Nil)
              True, glance.Public ->
                Ok(f <> ": binds " <> m <> ":" <> function <> " publicly")
              False, _ -> Ok(f <> ": binds " <> m <> ":" <> function)
            }
          glance.Attribute("external", _) ->
            Ok(f <> ": an @external of no known form")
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

/// What the Erlang source `f` calls that changes files, judged as the source
/// at `name` is.
fn erlang_changes(f: String, judged_as name: String) -> List(String) {
  let assert Ok(calls) = erlang_calls_of(f)
  list.filter_map(calls, fn(call) {
    let allowed =
      list.contains(erlang_calls, call)
      || { name == dir_ffi && string.starts_with(call, "file:") }
      || {
        name == launch_ffi
        && list.contains(
          [
            "erlang:open_port/2", "erlang:port_close/1",
            "httpc:request/4 [{ssl,[{verify,verify_peer},{cacerts,public_key:cacerts_get()},{customize_hostname_check,[{match_fun,public_key:pkix_verify_hostname_match_fun(https)}]}]},{autoredirect,true}] [{body_format,binary}]",
          ],
          call,
        )
      }
    case allowed {
      True -> Error(Nil)
      False -> Ok(f <> ": " <> call)
    }
  })
}

@external(erlang, "dir_test_ffi", "calls")
fn erlang_calls_of(path: String) -> Result(List(String), String)

/// Ways to write a file or start a program from Erlang, each with what the
/// check finds of it. An earlier, textual check let each through.
const planted_erlang = [
  #("", "file : write_file(\"a\", \"x\")", "file:write_file/2"),
  #("", "file:\n  write_file(\"a\", \"x\")", "file:write_file/2"),
  #("", "file:write_file (\"a\", \"x\")", "file:write_file/2"),
  #("", "file:'write_file'(\"a\", \"x\")", "file:write_file/2"),
  #("", "fun file:write_file/2", "file:write_file/2"),
  #(
    "-import(file, [write_file/2]).",
    "write_file(\"a\", \"x\")",
    "file:write_file/2",
  ),
  #(
    "-define(CALL, file:write_file).",
    "?CALL(\"a\", \"x\")",
    "file:write_file/2",
  ),
  #("", "apply (file, write_file, [\"a\", \"x\"])", "file:write_file/2"),
  #("", "spawn(file, write_file, [\"a\", \"x\"])", "erlang:spawn/3"),
  #("", "open_port ({spawn, \"touch a\"}, [])", "erlang:open_port/2"),
  #("", "M = hd(init:get_plain_arguments()), M:write_file(\"a\", \"x\")", "M:F"),
]

/// Calls of httpc the launch FFI may not make, each with what the check finds
/// of it: only the HTTP options and options it passes are allowed.
const planted_httpc = [
  #(
    "httpc:request(get, {\"u\", []}, [], [{stream, \"a\"}])",
    "httpc:request/4 [] [{stream,\"a\"}]",
  ),
  #(
    "httpc:request(get, {\"u\", []}, [], [self()])",
    "httpc:request/4 [] [erlang:self()]",
  ),
  #(
    "httpc:request(get, {\"u\", []}, [{autoredirect, true}], [{body_format, binary}])",
    "httpc:request/4 [{autoredirect,true}] [{body_format,binary}]",
  ),
  #(
    "O = [{body_format, binary}], lists:foreach(fun(O) -> httpc:request(get, {\"u\", []}, [], O) end, [[{stream, \"a\"}]])",
    "httpc:request/4 [] _",
  ),
]

pub fn a_planted_erlang_write_is_found_test() {
  let base = "build/dir_test/" <> int.to_string(int.random(1_000_000_000))
  let assert Ok(Nil) = simplifile.create_directory_all(base)
  list.index_map(planted_erlang, fn(planted, i) {
    let #(attribute, body, call) = planted
    let name = "planted_" <> int.to_string(i)
    let f = base <> "/" <> name <> ".erl"
    let source =
      string.join(
        ["-module(" <> name <> ").", "-export([a/0]).", attribute, "a() ->"],
        "\n",
      )
      <> "\n    "
      <> body
      <> ".\n"
    let assert Ok(Nil) = simplifile.write(f, source)
    assert erlang_changes(f, judged_as: f) == [f <> ": " <> call]
  })
  list.index_map(planted_httpc, fn(planted, i) {
    let #(body, call) = planted
    let name = "planted_httpc_" <> int.to_string(i)
    let f = base <> "/" <> name <> ".erl"
    let source =
      "-module(" <> name <> ").\n-export([a/0]).\na() ->\n    " <> body <> ".\n"
    let assert Ok(Nil) = simplifile.write(f, source)
    let found = erlang_changes(f, judged_as: launch_ffi)
    assert list.filter(found, string.contains(_, ": httpc:"))
      == [f <> ": " <> call]
  })
}

pub fn a_planted_ffi_binding_is_found_test() {
  let other = "src/tazuna/internal/syntax.gleam"
  let spawn = fn(publicity) {
    "@external(erlang, \"tazuna_launch_ffi\", \"spawn\")\n"
    <> publicity
    <> "fn spawn(path: String, args: List(String)) -> Nil\n"
  }
  let launch = "src/tazuna/internal/launch.gleam"
  let assert [_] = gleam_changes(other, spawn(""))
  let assert [_] = gleam_changes(launch, spawn("pub "))
  let assert [] = gleam_changes(launch, spawn(""))
}
