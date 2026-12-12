//// The launcher's only writer: every file it creates or overwrites is under
//// one of its write targets, and no name below a target's root is followed
//// as a symbolic link, so a link inside a target never takes a write outside
//// it. `dir_test` fails on a call that changes files anywhere else.
////
//// A path the launcher writes fits the limits Tazuna.Dir states, which
//// `protocol` holds as gen-dsl writes them: the engine and the launcher take
//// or refuse the same paths, with the same line.

import gleam/bit_array
import gleam/list
import gleam/result
import gleam/string
import simplifile
import tazuna/internal/protocol

/// Where the launcher may create and overwrite files. The working directory
/// is the Gleam project's.
pub type WriteTarget {
  /// `build/tazuna` in the Gleam project, which holds the IR.
  Build
  /// `tazuna` in the user cache directory, in which the launcher keeps each
  /// version's engine and z3.
  UserCache(cache: String)
}

fn root(target: WriteTarget) -> String {
  case target {
    Build -> "build/tazuna"
    UserCache(cache) -> cache <> "/tazuna"
  }
}

/// The names of the IR the launcher converts `root` to below `Build`: the
/// digest of the root module's name, so its length is fixed however long the
/// name is.
pub fn ir(root: String) -> List(String) {
  [
    digest(bit_array.from_string(root), protocol.digest_length)
    <> protocol.ir_suffix,
  ]
}

/// The path of the file the names lead to from the target's root.
pub fn path(target: WriteTarget, names: List(String)) -> String {
  string.join([root(target), ..names], "/")
}

/// Writes `bits` to the file the names lead to, whole: to a part file that
/// no other writer names, then renamed over the file, so a killed or
/// concurrent run never leaves part of it for the next run to read.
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
      list.append(parent, [string.repeat("0", protocol.claim_length) <> ".part"]),
    ],
    names,
  ))
  let part =
    path(
      target,
      list.append(parent, [random_hex(protocol.claim_length) <> ".part"]),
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
    simplifile.rename(part, file) |> result.map_error(simplifile.describe_error)
  }
  |> result.map_error(fn(e) { "could not write " <> file <> ": " <> e })
}

/// The system the launcher runs on, as far as where and what it may write
/// differs: Linux stands for every system that is neither Windows nor macOS,
/// as in Tazuna.Dir.
pub type System {
  Windows
  Macos
  Linux
}

/// The system, from Erlang's name of it, such as `darwin/aarch64`. The
/// prefixes are Erlang's family names, not read from the toolchain file:
/// a system no release ships, run with `TAZUNA_ENGINE`, still needs one.
pub fn system() -> System {
  case system_name() {
    "darwin/" <> _ -> Macos
    "nt/" <> _ -> Windows
    _ -> Linux
  }
}

fn utf8_bytes(s: String) -> Int {
  bit_array.byte_size(bit_array.from_string(s))
}

/// Refuses, before the file system sees them, the paths `paths` name below
/// the target's root where one passes the platform's limits, as Tazuna.Dir's
/// `fits` does: a name longer than `name_limit` bytes on every platform, or a
/// path, with the working directory before a relative root, longer than the
/// platform opens. The line names `shown`, not the working directory.
fn fits(
  target: WriteTarget,
  paths: List(List(String)),
  shown: List(String),
) -> Result(Nil, String) {
  let #(limit, units) = case system() {
    Windows -> #(protocol.windows_path_limit, utf16_units)
    Macos -> #(protocol.macos_path_limit, utf8_bytes)
    Linux -> #(protocol.linux_path_limit, utf8_bytes)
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
        utf8_bytes(n) > protocol.name_limit
      })
      || units(base <> path(target, names)) > limit
    })
  case too_long {
    True -> Error(protocol.path_too_long(path(target, shown)))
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

/// Refuses names that leave the target, and a name below the root that is a
/// symbolic link.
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

@external(erlang, "tazuna_dir_ffi", "digest")
fn digest(bits: BitArray, digits: Int) -> String

/// The system as Erlang names it, as the toolchain file writes it for each
/// platform.
pub fn system_name() -> String {
  erlang_system_name()
}

@external(erlang, "tazuna_launch_ffi", "system_name")
fn erlang_system_name() -> String
