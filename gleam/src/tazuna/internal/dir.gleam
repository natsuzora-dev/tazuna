//// The launcher's only writer: every file it creates or overwrites is under
//// one of its write targets, and no name below a target's root is followed
//// as a symbolic link, so a link inside a target never takes a write outside
//// it. `dir_test` fails on a call that changes files anywhere else.

import gleam/int
import gleam/list
import gleam/result
import gleam/string
import simplifile

/// Where the launcher may create and overwrite files. The working directory
/// is the Gleam project's.
pub type Target {
  /// `build/tazuna` in the Gleam project, which holds the IR.
  Build
  /// `tazuna` in the user cache directory, in which the launcher keeps each
  /// version's engine and z3.
  UserCache(cache: String)
}

fn root(target: Target) -> String {
  case target {
    Build -> "build/tazuna"
    UserCache(cache) -> cache <> "/tazuna"
  }
}

/// The path of the file the names lead to from the target's root.
pub fn path(target: Target, names: List(String)) -> String {
  string.join([root(target), ..names], "/")
}

/// Writes `bits` to the file the names lead to, whole: to a part file that
/// no other writer names, then renamed over the file, so a killed or
/// concurrent run never leaves part of it for the next run to read.
pub fn write(
  target: Target,
  names: List(String),
  bits: BitArray,
  executable executable: Bool,
) -> Result(Nil, String) {
  let file = path(target, names)
  use _ <- result.try(guard(target, names))
  let part =
    file
    <> "."
    <> int.to_string(pid())
    <> "-"
    <> int.to_string(unique())
    <> ".part"
  let parent = path(target, list.take(names, list.length(names) - 1))
  {
    use _ <- result.try(
      simplifile.create_directory_all(parent)
      |> result.map_error(simplifile.describe_error),
    )
    use _ <- result.try(write_new(part, bits))
    use _ <- result.try(case executable {
      True ->
        simplifile.set_permissions_octal(part, 0o755)
        |> result.map_error(simplifile.describe_error)
      False -> Ok(Nil)
    })
    simplifile.rename(part, file) |> result.map_error(simplifile.describe_error)
  }
  |> result.map_error(fn(e) { "could not write " <> file <> ": " <> e })
}

/// Refuses names that leave the target, and a name below the root that is a
/// symbolic link.
fn guard(target: Target, names: List(String)) -> Result(Nil, String) {
  case list.find(names, fn(n) { !file_name(n) }) {
    Ok(n) ->
      Error(
        path(target, names)
        <> " names "
        <> string.inspect(n)
        <> " below "
        <> root(target)
        <> ", which is no file name there, so tazuna writes nothing at it",
      )
    Error(Nil) -> no_link(root(target), names)
  }
}

fn no_link(at: String, names: List(String)) -> Result(Nil, String) {
  case names {
    [] -> Ok(Nil)
    [n, ..rest] -> {
      let at = at <> "/" <> n
      case simplifile.link_info(at) {
        Error(_) -> Ok(Nil)
        Ok(info) ->
          case simplifile.file_info_type(info) {
            simplifile.Symlink ->
              Error(
                at
                <> " is a symbolic link: tazuna creates, overwrites and deletes no file through one",
              )
            _ -> no_link(at, rest)
          }
      }
    }
  }
}

fn file_name(n: String) -> Bool {
  n != ""
  && n != "."
  && n != ".."
  && !string.contains(n, "/")
  && !string.contains(n, "\\")
}

@external(erlang, "tazuna_dir_ffi", "write_new")
fn write_new(path: String, bits: BitArray) -> Result(Nil, String)

@external(erlang, "tazuna_dir_ffi", "unique")
fn unique() -> Int

@external(erlang, "tazuna_launch_ffi", "pid")
fn pid() -> Int
