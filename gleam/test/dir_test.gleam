import gleam/bit_array
import gleam/int
import gleam/list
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

const changes = [
  "write(", "write_bits(", "append(", "append_bits(", "delete(", "delete_file(",
  "delete_all(", "create_directory(", "create_directory_all(", "create_symlink(",
  "create_link(", "create_file(", "copy(", "copy_file(", "copy_directory(",
  "rename(", "rename_file(", "rename_directory(", "clear_directory(",
  "set_permissions(", "set_permissions_octal(", "touch(",
]

const erlang_changes = [
  "file:open(", "file:write_file(", "file:delete(", "file:del_dir",
  "file:rename(", "file:make_dir(", "file:make_symlink(", "file:make_link(",
  "file:copy(", "file:change_mode(", "file:write_file_info(",
]

/// The launcher changes files only in `dir.gleam` and its FFI: a call that
/// does elsewhere would write past its write targets' checks.
pub fn only_dir_changes_files_test() {
  let assert Ok(files) = simplifile.get_files("src")
  let found =
    list.flat_map(files, fn(f) {
      let assert Ok(source) = simplifile.read(f)
      let calls = case
        string.ends_with(f, ".gleam"),
        string.ends_with(f, ".erl")
      {
        True, _ if f != "src/tazuna/internal/dir.gleam" -> [
          "tazuna_dir_ffi",
          ..list.map(changes, fn(c) { "simplifile." <> c })
        ]
        _, True if f != "src/tazuna/internal/tazuna_dir_ffi.erl" ->
          erlang_changes
        _, _ -> []
      }
      list.filter_map(calls, fn(c) {
        case string.contains(source, c) {
          True -> Ok(f <> ": " <> c)
          False -> Error(Nil)
        }
      })
    })
  let assert [] = found
}
