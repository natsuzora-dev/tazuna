import gleam/bit_array
import gleam/int
import gleam/list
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

/// What Erlang's own modules, outside of `erlang`, give the launcher that
/// changes no file and starts no program. It is a list of what is known to be
/// so: whatever else is called is refused until somebody reads it and writes
/// it here. `file:write` takes a device, which only `file:open` makes of a
/// file, and `httpc:request` writes one only under its option `stream`.
const harmless = [
  "application:ensure_all_started", "application:get_key", "application:load",
  "binary:encode_hex", "binary:match", "binary:replace", "crypto:hash",
  "crypto:strong_rand_bytes", "erl_signal_handler:handle_event",
  "file:read_file", "file:write", "gen_event:swap_handler", "glance:module",
  "httpc:request", "init:get_plain_arguments", "io:put_chars", "io:setopts",
  "io_lib:format", "lists:append", "lists:reverse", "maps:values",
  "os:find_executable", "os:getenv", "os:type", "public_key:cacerts_get",
  "public_key:pkix_verify_hostname_match_fun", "simplifile:describe_error",
  "simplifile:is_file", "simplifile:read", "simplifile_erl:read_bits",
  "simplifile_erl:read_directory", "string:split",
  "unicode:characters_to_binary", "unicode:characters_to_list", "zlib:gunzip",
]

fn may_call(from: String, module: String, function: String) -> Bool {
  case from, module, function {
    // Only these change files.
    "tazuna@internal@dir", "simplifile", _
    | "tazuna@internal@dir", "simplifile_erl", _
    | "tazuna@internal@dir", "tazuna_dir_ffi", _
    | "tazuna_dir_ffi", "file", _
    -> True
    _, "tazuna_dir_ffi", _ -> False
    // And only these start a program: `gleam build` and the engine.
    "tazuna_launch_ffi", "erlang", "open_port"
    | "tazuna@internal@engine", "tazuna_launch_ffi", "capture"
    | "tazuna@internal@launch", "tazuna_launch_ffi", "gleam_build"
    | "tazuna@internal@launch", "tazuna_launch_ffi", "spawn"
    -> True
    _, "tazuna_launch_ffi", "capture"
    | _, "tazuna_launch_ffi", "gleam_build"
    | _, "tazuna_launch_ffi", "spawn"
    | _, "erlang", "open_port"
    | _, "erlang", "apply"
    -> False
    _, "erlang", _ -> True
    _, _, _ ->
      string.starts_with(module, "gleam")
      || string.starts_with(module, "tazuna")
      || list.contains(harmless, module <> ":" <> function)
  }
}

/// What a compiled module calls in others, or names as a function.
@external(erlang, "dir_test_ffi", "calls")
fn calls(beam: BitArray) -> List(#(String, String))

@external(erlang, "dir_test_ffi", "compiled")
fn compiled(erlang: String) -> BitArray

fn refused(from: String, beam: BitArray) -> List(String) {
  use #(module, function) <- list.filter_map(calls(beam))
  case may_call(from, module, function) {
    True -> Error(Nil)
    False -> Ok(from <> " calls " <> module <> ":" <> function)
  }
}

/// The launcher changes files only in `dir.gleam` and its FFI, where each path
/// is looked at. This reads what the compiler made of each module, Gleam and
/// Erlang alike, so no form of import, name or `@external` matters.
pub fn only_dir_changes_files_test() {
  let assert Ok(files) = simplifile.get_files("src")
  assert files != []
  let found = {
    use file <- list.flat_map(files)
    let assert Ok(#(name, _)) =
      string.split_once(string.drop_start(file, 4), on: ".")
    let module = case string.ends_with(file, ".erl") {
      True -> string.replace(name, "tazuna/internal/", "")
      False -> string.replace(name, "/", "@")
    }
    let assert Ok(beam) =
      simplifile.read_bits("build/dev/erlang/tazuna/ebin/" <> module <> ".beam")
    refused(module, beam)
  }
  assert found == []
}

pub fn a_planted_write_is_found_test() {
  let planted = fn(body) {
    refused(
      "tazuna@internal@launch",
      compiled("-module(planted). -export([a/1]). a(X) -> " <> body <> "."),
    )
  }
  assert planted("simplifile:write(X, X)")
    == ["tazuna@internal@launch calls simplifile:write"]
  assert planted("lists:foreach(fun simplifile:delete/1, X)")
    == [
      "tazuna@internal@launch calls lists:foreach",
      "tazuna@internal@launch calls simplifile:delete",
    ]
  assert planted("open_port({spawn, X}, [])")
    == ["tazuna@internal@launch calls erlang:open_port"]
}
