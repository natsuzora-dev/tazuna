//// Where the modules of a Gleam project are.

import gleam/list
import gleam/result
import simplifile
import tazuna/internal/syntax.{type Source, Source}

/// Finds a module in the project in the current directory: among the author's,
/// in these directories, or in a package that it depends on.
pub fn find(own: List(String)) -> fn(String) -> Result(Source, Nil) {
  let packages =
    simplifile.read_directory("build/packages")
    |> result.unwrap([])
    |> list.map(fn(p) { "build/packages/" <> p <> "/src" })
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
