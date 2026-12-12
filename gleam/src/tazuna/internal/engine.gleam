import gleam/bool
import gleam/int
import gleam/io
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/result
import gleam/string
import simplifile
import tazuna/internal/dir
import tazuna/internal/engine_pin
import tazuna/internal/protocol

/// The engine to run: `TAZUNA_ENGINE`'s, or the one fetched for the
/// platform. Either runs only if it is of this package's version, `version`,
/// so an engine of another version never reads the IR.
pub fn locate(version: String) -> Result(String, String) {
  use path <- result.try(case getenv("TAZUNA_ENGINE") {
    Ok(path) -> Ok(path)
    Error(Nil) -> fetch(dir.system_name(), version)
  })
  check_version(path, version)
}

/// The root module the command line `args` reads, as the engine at `path`
/// parses it: none for a line that reads no spec, and for a line no command
/// takes, whose `Usage.arguments` line the engine prints when run on it.
pub fn root(
  path: String,
  args: List(String),
) -> Result(Option(String), String) {
  use #(status, out) <- result.try(
    result.map_error(capture(path, [protocol.parse_flag, ..args]), fn(e) {
      "could not run " <> path <> ": " <> e
    }),
  )
  let root = case string.ends_with(out, "\n") {
    True -> string.drop_end(out, 1)
    False -> out
  }
  Ok(case status, root {
    0, "" -> None
    0, _ -> Some(root)
    _, _ -> None
  })
}

/// `path` if, run with `--version`, it prints `version` and exits 0.
fn check_version(path: String, version: String) -> Result(String, String) {
  use #(status, out) <- result.try(
    result.map_error(capture(path, [protocol.version_flag]), fn(e) {
      "could not run " <> path <> ": " <> e
    }),
  )
  let printed = string.trim_end(out)
  use <- bool.guard(status == 0 && printed == version, Ok(path))
  let first = case string.split_once(printed, "\n") {
    Ok(#(first, _)) -> first
    Error(Nil) -> printed
  }
  Error(
    path
    <> " is not the tazuna-engine "
    <> version
    <> " this package runs: with "
    <> protocol.version_flag
    <> ", it exited "
    <> int.to_string(status)
    <> " and printed "
    <> case first {
      "" -> "nothing"
      _ -> first
    },
  )
}

/// The engine of the platform the pin names for `system`, Erlang's name of
/// the system the launcher runs on, from the release of `version`.
fn fetch(system: String, version: String) -> Result(String, String) {
  let os = dir.system()
  case
    list.find(engine_pin.pins, fn(pin) { pin.system == system }),
    cache_root(os)
  {
    Error(Nil), _ ->
      Error(
        "tazuna "
        <> version
        <> " has no engine for "
        <> system
        <> ", as Erlang names this system; set TAZUNA_ENGINE to the path of a tazuna-engine executable",
      )
    _, Error(Nil) ->
      Error(
        "there is no user cache directory to keep the engine in (HOME, or LOCALAPPDATA on Windows, is not set)",
      )
    Ok(pin), Ok(root) -> {
      let place = [version, pin.platform]
      let exe = case os {
        dir.Windows -> ".exe"
        dir.Macos | dir.Linux -> ""
      }
      let cache = dir.UserCache(root)
      let z3 = list.append(place, ["z3" <> exe])
      // The engine runs only a z3 whose SHA-256 it holds, so the launcher
      // only fetches z3.
      use _ <- result.try(case simplifile.is_file(dir.path(cache, z3)) {
        Ok(True) -> Ok(Nil)
        _ -> {
          use bits <- result.try(download(
            version,
            "z3-" <> pin.platform <> ".gz",
          ))
          dir.write(cache, z3, bits, executable: True)
        }
      })
      install_engine(
        version,
        cache,
        list.append(place, ["tazuna-engine" <> exe]),
        "tazuna-engine-" <> pin.platform <> ".gz",
        pin.engine_sha256,
      )
    }
  }
}

/// The user cache directory: on Linux, and any other system, where XDG
/// says.
fn cache_root(os: dir.System) -> Result(String, Nil) {
  let home = fn(under) { result.map(getenv("HOME"), fn(h) { h <> under }) }
  case os, getenv("XDG_CACHE_HOME") {
    dir.Macos, _ -> home("/Library/Caches")
    dir.Windows, _ -> getenv("LOCALAPPDATA")
    dir.Linux, Ok(xdg) if xdg != "" -> Ok(xdg)
    dir.Linux, _ -> home("/.cache")
  }
}

/// The engine at `names` in the cache, fetched from the release's `asset`
/// first if the cache does not hold it. Its SHA-256 is checked against the
/// pin on every run, and before a fetched engine is kept, so the cache never
/// keeps an engine the pin refuses, and one that changed after the fetch is
/// refused, not run.
fn install_engine(
  version: String,
  cache: dir.WriteTarget,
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
      use bits <- result.try(download(version, asset))
      use _ <- result.try(pinned(
        url(version, asset) <> " unzips to an engine with",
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

/// Where the release of `version` serves `asset`.
fn url(version: String, asset: String) -> String {
  engine_pin.releases <> "/v" <> version <> "/" <> asset
}

/// The executable the release of `version`'s gzipped `asset` unzips to.
fn download(version: String, asset: String) -> Result(BitArray, String) {
  let url = url(version, asset)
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
fn capture(path: String, args: List(String)) -> Result(#(Int, String), String)

/// This package's version, gleam.toml's, which the engine it runs must have.
pub fn version() -> Result(String, String) {
  result.map_error(application_version(), fn(e) {
    "could not read this package's version from its application file: " <> e
  })
}

@external(erlang, "tazuna_launch_ffi", "version")
fn application_version() -> Result(String, String)

@external(erlang, "tazuna_launch_ffi", "read_url")
fn read_url(url: String) -> Result(BitArray, String)

@external(erlang, "tazuna_launch_ffi", "sha256_hex")
fn sha256_hex(bits: BitArray) -> String

@external(erlang, "tazuna_launch_ffi", "gunzip")
fn gunzip(bits: BitArray) -> Result(BitArray, String)
