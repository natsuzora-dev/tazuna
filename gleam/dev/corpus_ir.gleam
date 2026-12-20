//// Writes the IR of the converter corpus to build/corpus.ir.json, for
//// scripts/check to load in the engine, and the IR of the meaning corpus to
//// build/meaning.ir.json with the value BEAM computes for each of its cases
//// to build/meaning.beam.jsonl, for scripts/check to compare with the values
//// the engine computes, and the IR of the step fixtures to build/steps.ir.json,
//// for smt-check.

import corpus/meaning
import gleam/list
import gleam/string
import simplifile
import tazuna/internal/convert
import tazuna/internal/json.{type Json, Object, Str}
import tazuna/internal/spec_source.{Source}

fn source(dir: String, name: String) -> spec_source.Source {
  let path = dir <> "/corpus/" <> name <> ".gleam"
  let assert Ok(text) = simplifile.read(path)
  Source("corpus/" <> name, path, text)
}

pub fn sources() -> List(spec_source.Source) {
  list.map(["shapes", "main"], source("test", _))
}

pub fn reading(
  sources: List(spec_source.Source),
) -> fn(String) -> Result(spec_source.Source, Nil) {
  fn(module) { list.find(sources, fn(s) { s.module == module }) }
}

fn write_ir(sources: List(spec_source.Source), root: String, path: String) {
  let assert Ok(program) = convert.convert(reading(sources), root)
  let assert Ok(_) = simplifile.write(path, convert.ir_text(program))
  Nil
}

/// One line per case, as lean/GleamMeaning.lean prints the engine's.
fn lines(
  name: String,
  cases: List(#(String, a)),
  value: fn(a) -> Json,
) -> List(String) {
  list.map(cases, fn(c) {
    json.canonical(
      Object([#("case", Str(c.0)), #("list", Str(name)), #("value", value(c.1))]),
    )
    <> "\n"
  })
}

pub fn main() -> Nil {
  write_ir(sources(), "corpus/main", "build/corpus.ir.json")
  write_ir(
    [source("dev", "meaning")],
    "corpus/meaning",
    "build/meaning.ir.json",
  )
  write_ir([source("dev", "steps")], "corpus/steps", "build/steps.ir.json")
  let beam =
    list.flatten([
      lines("ints", meaning.ints(), json.Int),
      lines("strings", meaning.strings(), Str),
      lines("bools", meaning.bools(), json.Bool),
    ])
  let assert Ok(_) =
    simplifile.write("build/meaning.beam.jsonl", string.concat(beam))
  Nil
}
