//// Writes the IR of the converter corpus to build/corpus.ir.json, for scripts/check to load in the engine.

import gleam/list
import simplifile
import tazuna/internal/convert
import tazuna/internal/spec_source.{Source}

pub fn sources() -> List(spec_source.Source) {
  ["shapes", "main"]
  |> list.map(fn(name) {
    let path = "test/corpus/" <> name <> ".gleam"
    let assert Ok(text) = simplifile.read(path)
    Source("corpus/" <> name, path, text)
  })
}

pub fn reading(
  sources: List(spec_source.Source),
) -> fn(String) -> Result(spec_source.Source, Nil) {
  fn(module) { list.find(sources, fn(s) { s.module == module }) }
}

pub fn main() -> Nil {
  let assert Ok(program) = convert.convert(reading(sources()), "corpus/main")
  let assert Ok(_) =
    simplifile.write("build/corpus.ir.json", convert.ir_text(program))
  Nil
}
