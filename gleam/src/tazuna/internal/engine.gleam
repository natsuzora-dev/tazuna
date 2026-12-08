import gleam/bool
import gleam/int
import gleam/io
import gleam/list
import gleam/result
import gleam/string
import simplifile
import tazuna/internal/dir
import tazuna/internal/engine_pin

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
      let place = [engine_pin.version, platform.name]
      let exe = case platform.os {
        Windows -> ".exe"
        Darwin | Xdg -> ""
      }
      let cache = dir.UserCache(root)
      let z3 = list.append(place, ["z3" <> exe])
      // The engine runs only a z3 whose SHA-256 it holds, so the launcher
      // only fetches z3.
      use _ <- result.try(case simplifile.is_file(dir.path(cache, z3)) {
        Ok(True) -> Ok(Nil)
        _ -> {
          use bits <- result.try(download("z3-" <> platform.name <> ".gz"))
          dir.write(cache, z3, bits, executable: True)
        }
      })
      install_engine(
        cache,
        list.append(place, ["tazuna-engine" <> exe]),
        "tazuna-engine-" <> platform.name <> ".gz",
        pin.engine_sha256,
      )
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

/// The engine at `names` in the cache, fetched from the release's `asset`
/// first if the cache does not hold it. Its SHA-256 is checked against the
/// pin on every run, and before a fetched engine is kept, so the cache never
/// keeps an engine the pin refuses, and one that changed after the fetch is
/// refused, not run.
fn install_engine(
  cache: dir.Target,
  names: List(String),
  asset: String,
  sha256: String,
) -> Result(String, String) {
  let path = dir.path(cache, names)
  case simplifile.is_file(path) {
    Ok(True) -> {
      use bits <- result.try(
        result.map_error(simplifile.read_bits(path), fn(e) {
          "could not read " <> path <> ": " <> simplifile.describe_error(e)
        }),
      )
      use _ <- result.try(pinned(
        path <> " has",
        bits,
        sha256,
        "; delete it, and the next run fetches it again",
      ))
      Ok(path)
    }
    _ -> {
      use bits <- result.try(download(asset))
      use _ <- result.try(pinned(
        engine_pin.release <> "/" <> asset <> " unzips to an engine with",
        bits,
        sha256,
        "",
      ))
      use _ <- result.try(dir.write(cache, names, bits, executable: True))
      Ok(path)
    }
  }
}

/// `Ok` if `bits` have the SHA-256 `sha256`; else an error that starts with
/// `what` and ends with `advice`.
fn pinned(
  what: String,
  bits: BitArray,
  sha256: String,
  advice: String,
) -> Result(Nil, String) {
  let sha = sha256_hex(bits)
  use <- bool.guard(sha == sha256, Ok(Nil))
  Error(
    what
    <> " SHA-256 "
    <> sha
    <> ", not the "
    <> sha256
    <> " this package pins"
    <> advice,
  )
}

/// The executable the release's gzipped `asset` unzips to.
fn download(asset: String) -> Result(BitArray, String) {
  let url = engine_pin.release <> "/" <> asset
  io.println_error("tazuna: fetching " <> url)
  use gz <- result.try(
    result.map_error(read_url(url), fn(e) {
      "could not download " <> url <> ": " <> e
    }),
  )
  result.map_error(gunzip(gz), fn(e) { url <> " does not unzip: " <> e })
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
