//// Writes the program of each root module that it is given, a line for each, as the engine reads it:
////
////     gleam run -m read -- build/specs.jsonl specs/charge/spec ..

import gleam/io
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
  let find = project.find(["src", "test", "dev", "../wrong/src"])
  let lines =
    list.filter_map(roots, fn(root) {
      case syntax.read(find, root) {
        Ok(program) -> Ok(program <> "\n")
        Error(findings) -> {
          io.println_error(root <> ": " <> string.inspect(findings))
          Error(Nil)
        }
      }
    })
  let assert Ok(Nil) = simplifile.write(out, string.concat(lines))
  Nil
}
