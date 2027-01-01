//// Writes the program of each root module that it is given, a line for each, as the engine reads it:
////
////     gleam run -m read -- build/specs.jsonl specs/charge/spec ..

import gleam/list
import gleam/string
import simplifile
import tazuna/internal/project
import tazuna/internal/syntax

type Charlist

@external(erlang, "init", "get_plain_arguments")
fn arguments() -> List(Charlist)

@external(erlang, "unicode", "characters_to_binary")
fn text(of: Charlist) -> String

pub fn main() -> Nil {
  let assert [out, ..roots] = list.map(arguments(), text)
  let find = project.find(["src", "test", "dev", "../test/wrong/src"])
  let programs =
    list.map(roots, fn(root) {
      case syntax.read(find, root) {
        Ok(program) -> program <> "\n"
        Error(findings) -> panic as { root <> ": " <> string.inspect(findings) }
      }
    })
  let assert Ok(Nil) = simplifile.write(out, string.concat(programs))
  Nil
}
