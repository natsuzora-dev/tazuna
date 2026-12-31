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

/// The names, below `Build`, of the program of the spec in this module: made
/// of a digest, so they are of one length however long the module's name is.
pub fn program(root: String) -> List(String) {
  [
    string.slice(sha256(bit_array.from_string(root)), 0, agreed.digest_length)
    <> agreed.program_suffix,
  ]
}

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
      list.append(parent, [string.repeat("0", agreed.claim_length) <> ".part"]),
    ],
    names,
  ))
  let part =
    path(
      target,
      list.append(parent, [random_hex(agreed.claim_length) <> ".part"]),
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

/// `Other` is every system that is neither Windows nor macOS, Linux among them.
pub type System {
  Windows
  Macos
  Other
}

/// The system, from Erlang's name of it, such as `darwin/aarch64`. The
/// prefixes are Erlang's family names, not read from the toolchain file:
/// a system no release ships, run with `TAZUNA_ENGINE`, still needs one.
pub fn system() -> System {
  case system_name() {
    "darwin/" <> _ -> Macos
    "nt/" <> _ -> Windows
    _ -> Other
  }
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
  let #(limit, units) = case system() {
    Windows -> #(agreed.windows_path_limit, utf16_units)
    Macos -> #(agreed.macos_path_limit, utf8_bytes)
    Other -> #(agreed.other_path_limit, utf8_bytes)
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

/// The SHA-256 of the bits, in lower-case hex digits.
pub fn sha256(bits: BitArray) -> String {
  sha256_hex(bits)
}

@external(erlang, "tazuna_dir_ffi", "sha256_hex")
fn sha256_hex(bits: BitArray) -> String

/// The system as Erlang names it, as the toolchain file writes it for each
/// platform.
pub fn system_name() -> String {
  erlang_system_name()
}

@external(erlang, "tazuna_launch_ffi", "system_name")
fn erlang_system_name() -> String
