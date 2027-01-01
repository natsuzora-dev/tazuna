import gleam/bool
import gleam/io
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/result
import simplifile
import tazuna/internal/agreed
import tazuna/internal/digest
import tazuna/internal/dir
import tazuna/internal/engine_pin
import tazuna/internal/system

/// The engine for this package, and the root module that the command line
/// `args` speaks of, as the engine reads it; none for a line that speaks of no
/// spec or that is wrong, which the engine then says.
pub type Engine {
  Engine(path: String, root: Option(String))
}

/// The one at `TAZUNA_ENGINE`, or the one fetched for this platform. Either is
/// run only if it is of this package's version, so an engine of another version
/// never reads a program.
pub fn find(args: List(String)) -> Result(Engine, String) {
  use version <- result.try(
    result.map_error(version(), fn(e) {
      "could not read this package's version from its application file: " <> e
    }),
  )
  use path <- result.try(case getenv("TAZUNA_ENGINE") {
    Ok(path) -> Ok(path)
    Error(Nil) -> fetch(system.name(), version)
  })
  use asked <- result.try(
    run(path, [agreed.ask_flag, ..args], [], list.prepend)
    |> result.map_error(fn(e) { "could not run " <> path <> ": " <> e }),
  )
  case asked {
    Ended(0, True, _, ["", printed]) if printed == version ->
      Ok(Engine(path, None))
    Ended(0, True, _, [root, printed]) if printed == version ->
      Ok(Engine(path, Some(root)))
    _ ->
      Error(
        path
        <> " is not the tazuna-engine "
        <> version
        <> " that this package runs. Let TAZUNA_ENGINE name that one, or unset it, and the engine is fetched.",
      )
  }
}

/// How a run of the engine ended. `whole`: it said that it had printed its
/// last line. `unfinished`: it stopped in the middle of a line, which went to
/// the standard error output.
pub type Ended(out) {
  Ended(status: Int, whole: Bool, unfinished: Bool, out: out)
}

/// Runs the engine, folding each line that it prints.
pub fn run(
  path: String,
  args: List(String),
  from: out,
  take: fn(out, String) -> out,
) -> Result(Ended(out), String) {
  spawn(path, [agreed.watch_flag, ..args], agreed.end_line, from, take)
}

fn fetch(name: String, version: String) -> Result(String, String) {
  let os = system.this()
  case
    list.find(engine_pin.pins, fn(pin) { pin.system == name }),
    cache_root(os)
  {
    Error(Nil), _ ->
      Error(
        "tazuna "
        <> version
        <> " has no engine for "
        <> name
        <> ", as Erlang names this system; set TAZUNA_ENGINE to the path of a tazuna-engine executable",
      )
    _, Error(Nil) ->
      Error(
        "there is no user cache directory to keep the engine in (HOME, or LOCALAPPDATA on Windows, is not set)",
      )
    Ok(pin), Ok(root) -> {
      let place = [version, pin.platform]
      let exe = case os {
        system.Windows -> ".exe"
        system.Macos | system.Other -> ""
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

fn cache_root(os: system.System) -> Result(String, Nil) {
  let home = fn(under) { result.map(getenv("HOME"), fn(h) { h <> under }) }
  case os, getenv("XDG_CACHE_HOME") {
    system.Macos, _ -> home("/Library/Caches")
    system.Windows, _ -> getenv("LOCALAPPDATA")
    system.Other, Ok(xdg) if xdg != "" -> Ok(xdg)
    system.Other, _ -> home("/.cache")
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

fn pinned(
  what: String,
  bits: BitArray,
  sha256: String,
  advice: String,
) -> Result(Nil, String) {
  let sha = digest.sha256(bits)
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

fn url(version: String, asset: String) -> String {
  engine_pin.releases <> "/v" <> version <> "/" <> asset
}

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

@external(erlang, "tazuna_launch_ffi", "spawn")
fn spawn(
  path: String,
  args: List(String),
  end: String,
  from: out,
  take: fn(out, String) -> out,
) -> Result(Ended(out), String)

@external(erlang, "tazuna_launch_ffi", "version")
fn version() -> Result(String, String)

@external(erlang, "tazuna_launch_ffi", "read_url")
fn read_url(url: String) -> Result(BitArray, String)

@external(erlang, "tazuna_launch_ffi", "gunzip")
fn gunzip(bits: BitArray) -> Result(BitArray, String)
