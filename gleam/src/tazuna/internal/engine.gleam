import gleam/bool
import gleam/int
import gleam/io
import gleam/list
import gleam/result
import gleam/string
import simplifile
import tazuna/internal/engine_pin.{type Asset}

/// The platform the launcher runs on: its name, as the release's assets
/// name it, such as `darwin-arm64`, and its operating system.
type Platform {
  Platform(name: String, os: Os)
}

type Os {
  Darwin
  Windows
  /// Linux and the other systems that keep caches where XDG says.
  Xdg
}

/// The engine to run: `TAZUNA_ENGINE`'s, or the one fetched for the
/// platform. Either runs only if it is of this package's version, so an
/// engine of another version never reads the IR.
pub fn locate() -> Result(String, String) {
  use path <- result.try(case getenv("TAZUNA_ENGINE") {
    Ok(path) -> Ok(path)
    Error(Nil) -> fetch(platform())
  })
  check_version(path)
}

/// `path` if, run with no arguments, it prints the `Engine.version` line of
/// this package's version and exits 0.
fn check_version(path: String) -> Result(String, String) {
  let expected =
    "{\"kind\":\"Engine.version\",\"version\":\"" <> engine_pin.version <> "\"}"
  use #(status, out) <- result.try(
    result.map_error(capture(path), fn(e) {
      "could not run " <> path <> ": " <> e
    }),
  )
  let printed = string.trim_end(out)
  use <- bool.guard(status == 0 && printed == expected, Ok(path))
  let first = case string.split_once(printed, "\n") {
    Ok(#(first, _)) -> first
    Error(Nil) -> printed
  }
  Error(
    path
    <> " is not the tazuna-engine "
    <> engine_pin.version
    <> " this package runs: with no arguments, it exited "
    <> int.to_string(status)
    <> " and printed "
    <> case first {
      "" -> "nothing"
      _ -> first
    },
  )
}

fn platform() -> Platform {
  let #(os, arch) = os_arch()
  Platform(os <> "-" <> arch, case os {
    "darwin" -> Darwin
    "win32" -> Windows
    _ -> Xdg
  })
}

fn fetch(platform: Platform) -> Result(String, String) {
  case
    list.find(engine_pin.pins, fn(pin) { pin.platform == platform.name }),
    cache_root(platform.os)
  {
    Error(Nil), _ ->
      Error(
        "tazuna "
        <> engine_pin.version
        <> " has no engine for "
        <> platform.name
        <> "; set TAZUNA_ENGINE to the path of a tazuna-engine executable",
      )
    _, Error(Nil) ->
      Error(
        "there is no user cache directory to keep the engine in (HOME, or LOCALAPPDATA on Windows, is not set)",
      )
    Ok(pin), Ok(root) -> {
      let dir = root <> "/tazuna/" <> engine_pin.version <> "/" <> platform.name
      let exe = case platform.os {
        Windows -> ".exe"
        Darwin | Xdg -> ""
      }
      use _ <- result.try(install(dir, "z3" <> exe, pin.z3))
      install(dir, "tazuna-engine" <> exe, pin.engine)
    }
  }
}

fn cache_root(os: Os) -> Result(String, Nil) {
  let home = fn(under) { result.map(getenv("HOME"), fn(h) { h <> under }) }
  case os, getenv("XDG_CACHE_HOME") {
    Darwin, _ -> home("/Library/Caches")
    Windows, _ -> getenv("LOCALAPPDATA")
    Xdg, Ok(dir) if dir != "" -> Ok(dir)
    Xdg, _ -> home("/.cache")
  }
}

/// The executable at `dir/name`, fetched first if the cache does not hold
/// it. Every run checks it against the pin, so a cached file that changed
/// after the fetch is refused, not run.
fn install(dir: String, name: String, asset: Asset) -> Result(String, String) {
  let path = dir <> "/" <> name
  use _ <- result.try(case simplifile.is_file(path) {
    Ok(True) -> Ok(Nil)
    _ -> fetch_asset(dir, path, asset)
  })
  use bits <- result.try(
    result.map_error(simplifile.read_bits(path), fn(e) {
      "could not read " <> path <> ": " <> simplifile.describe_error(e)
    }),
  )
  let sha = sha256_hex(bits)
  use <- bool.guard(
    sha != asset.executable_sha256,
    Error(
      path
      <> " has SHA-256 "
      <> sha
      <> ", not the "
      <> asset.executable_sha256
      <> " this package pins; delete it, and the next run fetches it again",
    ),
  )
  Ok(path)
}

fn fetch_asset(dir: String, path: String, asset: Asset) -> Result(Nil, String) {
  let url = engine_pin.release <> "/" <> asset.name
  io.println_error("tazuna: fetching " <> url)
  use gz <- result.try(
    result.map_error(read_url(url), fn(e) {
      "could not download " <> url <> ": " <> e
    }),
  )
  let sha = sha256_hex(gz)
  use <- bool.guard(
    sha != asset.sha256,
    Error(
      url
      <> " has SHA-256 "
      <> sha
      <> ", not the "
      <> asset.sha256
      <> " this package pins",
    ),
  )
  use bits <- result.try(
    result.map_error(gunzip(gz), fn(e) { url <> " does not unzip: " <> e }),
  )
  write_executable_atomically(dir, path, bits)
}

fn write_executable_atomically(
  dir: String,
  path: String,
  bits: BitArray,
) -> Result(Nil, String) {
  let part = path <> ".part" <> string.inspect(pid())
  {
    use _ <- result.try(simplifile.create_directory_all(dir))
    use _ <- result.try(simplifile.write_bits(part, bits))
    use _ <- result.try(simplifile.set_permissions_octal(part, 0o755))
    simplifile.rename(part, path)
  }
  |> result.map_error(fn(e) {
    "could not write " <> path <> ": " <> simplifile.describe_error(e)
  })
}

@external(erlang, "tazuna_launch_ffi", "getenv")
fn getenv(name: String) -> Result(String, Nil)

@external(erlang, "tazuna_launch_ffi", "capture")
fn capture(path: String) -> Result(#(Int, String), String)

@external(erlang, "tazuna_launch_ffi", "os_arch")
fn os_arch() -> #(String, String)

@external(erlang, "tazuna_launch_ffi", "read_url")
fn read_url(url: String) -> Result(BitArray, String)

@external(erlang, "tazuna_launch_ffi", "sha256_hex")
fn sha256_hex(bits: BitArray) -> String

@external(erlang, "tazuna_launch_ffi", "gunzip")
fn gunzip(bits: BitArray) -> Result(BitArray, String)

@external(erlang, "tazuna_launch_ffi", "pid")
fn pid() -> Int
