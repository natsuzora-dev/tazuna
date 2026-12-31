//// Where the modules of a Gleam project are.

import gleam/list
import gleam/result
import gleam/string
import simplifile
import tazuna/internal/syntax.{type Source, Source}

/// Finds a module in the project in the current directory: among the author's,
/// in these directories, or in a package that it depends on.
pub fn find(own: List(String)) -> fn(String) -> Result(Source, Nil) {
  let packages = list.append(beside(), fetched())
  fn(module) {
    let source = fn(dirs, own) {
      list.find_map(dirs, fn(dir) {
        let path = dir <> "/" <> module <> ".gleam"
        simplifile.read(path)
        |> result.map(Source(module, path, own, _))
        |> result.replace_error(Nil)
      })
    }
    source(own, True) |> result.lazy_or(fn() { source(packages, False) })
  }
}

fn fetched() -> List(String) {
  simplifile.read_directory("build/packages")
  |> result.unwrap([])
  |> list.map(fn(p) { "build/packages/" <> p <> "/src" })
}

/// Packages that are used from where they are on this disk. Gleam lists them
/// in the manifest that it writes, one on each line, with a `path`.
fn beside() -> List(String) {
  simplifile.read("manifest.toml")
  |> result.unwrap("")
  |> string.split("\n")
  |> list.filter_map(fn(line) {
    use #(_, after) <- result.try(string.split_once(line, ", path = \""))
    use #(path, _) <- result.map(string.split_once(after, "\""))
    path <> "/src"
  })
}
