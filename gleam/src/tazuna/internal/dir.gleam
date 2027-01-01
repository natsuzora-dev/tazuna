//// The launcher's only writer. Every file that it makes or replaces is below
//// one of its write targets, and no name below a target's root is followed
//// as a symbolic link, so a link in a target never takes a write outside it.
//// `dir_test` fails on a call that changes files anywhere else.
////
//// A path that it writes fits the limits of the engine's own writer
//// (lean/Tazuna/Dir.lean), so both take and refuse the same paths, with the
//// same words.

import gleam/bit_array
import gleam/list
import gleam/result
import gleam/string
import simplifile
import tazuna/internal/agreed
import tazuna/internal/system

/// The working directory is the Gleam project's.
pub type WriteTarget {
  Build
  UserCache(cache: String)
}

fn root(target: WriteTarget) -> String {
  case target {
    Build -> "build/tazuna"
    UserCache(cache) -> cache <> "/tazuna"
  }
}

pub fn path(target: WriteTarget, names: List(String)) -> String {
  string.join([root(target), ..names], "/")
}

/// Writes `bits` to the file the names lead to, whole, unless there is one,
/// which then stays. It goes to a part file that no other writer names, which
/// then gets the name, so a killed or concurrent run never leaves part of it
/// for the next run to read.
pub fn write(
  target: WriteTarget,
  names: List(String),
  bits: BitArray,
  executable executable: Bool,
) -> Result(Nil, String) {
  let file = path(target, names)
  use _ <- result.try(guard(target, names))
  let parent = list.take(names, list.length(names) - 1)
  use _ <- result.try(fits(
    target,
    [
      names,
      list.append(parent, [string.repeat("0", agreed.claim_length) <> ".part"]),
    ],
    names,
  ))
  let part =
    path(
      target,
      list.append(parent, [own_name(agreed.claim_length) <> ".part"]),
    )
  {
    use _ <- result.try(
      simplifile.create_directory_all(path(target, parent))
      |> result.map_error(simplifile.describe_error),
    )
    use _ <- result.try(write_new(part, bits))
    use _ <- result.try(case executable {
      True ->
        simplifile.set_permissions_octal(part, 0o755)
        |> result.map_error(simplifile.describe_error)
      False -> Ok(Nil)
    })
    let placed = place(part, file)
    let _ = simplifile.delete_file(part)
    placed
  }
  |> result.map_error(fn(e) { "could not write " <> file <> ": " <> e })
}

/// A link and no rename: that replaces what another run has just put there, and
/// on Windows the file is then gone for a moment, or is not replaced while
/// someone reads it.
fn place(part: String, file: String) -> Result(Nil, String) {
  case simplifile.create_link(part, file), simplifile.is_file(file) {
    Ok(Nil), _ | Error(simplifile.Eexist), Ok(True) -> Ok(Nil)
    Error(simplifile.Eexist), _ ->
      Error(simplifile.describe_error(simplifile.Eexist))
    // Not every file system has links.
    Error(_), _ ->
      simplifile.rename(part, file)
      |> result.map_error(simplifile.describe_error)
  }
}

/// Deletes the file, where the system lets it: a file that stays does no harm.
pub fn remove(target: WriteTarget, names: List(String)) -> Nil {
  let _ =
    guard(target, names)
    |> result.map(fn(_) { simplifile.delete_file(path(target, names)) })
  Nil
}

/// A name that no other run uses.
pub fn own_name(digits: Int) -> String {
  random_hex(digits)
}

fn utf8_bytes(s: String) -> Int {
  bit_array.byte_size(bit_array.from_string(s))
}

/// Tazuna.Dir's `fits`, before the file system sees the paths. The line names
/// `shown`, not the working directory.
fn fits(
  target: WriteTarget,
  paths: List(List(String)),
  shown: List(String),
) -> Result(Nil, String) {
  let #(limit, units) = case system.this() {
    system.Windows -> #(agreed.windows_path_limit, utf16_units)
    system.Macos -> #(agreed.macos_path_limit, utf8_bytes)
    system.Other -> #(agreed.other_path_limit, utf8_bytes)
  }
  use base <- result.try(case target {
    Build ->
      simplifile.current_directory()
      |> result.map(fn(cwd) { cwd <> "/" })
      |> result.map_error(fn(e) {
        "could not read the working directory: " <> simplifile.describe_error(e)
      })
    UserCache(_) -> Ok("")
  })
  let root_names = string.split(root(target), "/")
  let too_long =
    list.any(paths, fn(names) {
      list.any(list.append(root_names, names), fn(n) {
        utf8_bytes(n) > agreed.name_limit
      })
      || units(base <> path(target, names)) > limit
    })
  case too_long {
    True -> Error(agreed.path_too_long(path(target, shown)))
    False -> Ok(Nil)
  }
}

fn utf16_units(s: String) -> Int {
  string.to_utf_codepoints(s)
  |> list.fold(0, fn(n, c) {
    case string.utf_codepoint_to_int(c) > 0xFFFF {
      True -> n + 2
      False -> n + 1
    }
  })
}

fn guard(target: WriteTarget, names: List(String)) -> Result(Nil, String) {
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
        Error(simplifile.Enoent) -> Ok(Nil)
        Error(e) ->
          Error("could not read " <> at <> ": " <> simplifile.describe_error(e))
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

@external(erlang, "tazuna_dir_ffi", "random_hex")
fn random_hex(digits: Int) -> String
