//// Whether a term means what its Gleam text means. No proof can say that, so
//// the functions of dev/corpus are run both on Erlang and as terms:
////
////     gleam run -m meaning                            the input of both
////     cd build/meaning && gleam run                   Erlang's answers
////     engine-check gleam build/meaning.jsonl values   Lean's
////
//// tazuna's own functions do nothing in Gleam, so the first side is a project
//// whose copy of them calls dev/runs.erl. The first programs are the corpus as
//// it is. Each of the others has one thing changed as a wrong translation would
//// have it, and the function named has to give another answer.

import gleam/io
import gleam/list
import gleam/result
import gleam/string
import simplifile
import tazuna/internal/project
import tazuna/internal/syntax.{type Source, Source}

const modules = [
  "corpus/syntax",
  "corpus/fields",
  "corpus/everyday",
  "corpus/deep",
  "corpus/built_ins",
  "corpus/parts",
]

/// In the corpus's `module` the one place that reads `old`, and the functions
/// that have to give something else by the change.
type Wrong {
  Wrong(module: String, old: String, new: String, seen: List(String))
}

fn wrongs() -> List(Wrong) {
  let syntax = fn(old, new, seen) { Wrong("corpus/syntax", old, new, seen) }
  let parts = fn(old, new, seen) { Wrong("corpus/parts", old, new, seen) }
  [
    // An argument in the place of another.
    syntax("fn(a, b) { a - b })", "fn(a, b) { b - a })", ["minus"]),
    syntax("sub(minus: 3, from: 10)", "sub(3, 10)", ["calls"]),
    syntax("10 |> sub(3, _)", "10 |> sub(3)", ["pipes"]),
    // A clause before the one that it follows.
    syntax(
      "_, 0 if n > 50 -> 1\n      _, 0 -> 2",
      "_, 0 -> 2\n      _, 0 if n > 50 -> 1",
      ["first_that_fits"],
    ),
    syntax("Circle(0) -> #(0, \"\")\n      ", "", ["on_shapes"]),
    // `/` and `%` that go down and not towards nothing.
    syntax(
      "on_pairs(fn(a, b) { a / b })",
      "on_pairs(fn(a, b) {
    case a % b != 0 && a < 0 != { b < 0 } {
      True -> a / b - 1
      False -> a / b
    }
  })",
      ["divide"],
    ),
    syntax(
      "on_pairs(fn(a, b) { a % b })",
      "on_pairs(fn(a, b) {
    case a % b != 0 && a < 0 != { b < 0 } {
      True -> a % b + b
      False -> a % b
    }
  })",
      ["remainder"],
    ),
    // A name that is another's again, or the other's too soon.
    syntax("let x = x + 10\n", "let _ = x + 10\n", ["shadowed"]),
    syntax("let n = 50\n", "let n = 3\n", ["captured"]),
    syntax("fn(m) { m + n }\n  let n = 50", "fn(m) { m + 50 }\n  let n = 50", [
      "captured",
    ]),
    Wrong(
      "corpus/built_ins",
      "table.merge(ages(), over), table.merge(over, ages())",
      "table.merge(over, ages()), table.merge(ages(), over)",
      ["table_merged"],
    ),
    // The last item of a list for each.
    parts(
      "Ok(\n        list.flat_map([ask.what.a, ask.what.b], fn(n) { [Moved(n), Moved(-n)] }),",
      "Ok(\n        list.flat_map([ask.what.b, ask.what.b], fn(n) { [Moved(n), Moved(-n)] }),",
      ["desk.each_twice.events"],
    ),
    parts("[told.other, told.n]", "[told.n, told.n]", ["desk.hear_order.events"]),
    // One part, or what it is given, in the place of another.
    parts("#(4, 1)", "#(1, 4)", ["desk.start"]),
    parts("n, data.low))", "data.low, n))", ["desk.apply"]),
    parts(
      "data.after.low == data.before.low +",
      "data.before.low == data.after.low +",
      [
        "desk.in_steps.ensures.low_goes_up_by_one",
      ],
    ),
    parts("level > ask.what.b", "level > ask.what.a", ["desk.in_steps.allows"]),
    parts("row.key * 10 + row.value.n", "row.value.n * 10 + row.key", [
      "desk.wait_is_over.events",
    ]),
    parts("Told(other: n, n: 7)", "Told(n, 7)", ["desk.bills.messages"]),
    parts(
      "bag.size(tazuna.heard(own, orders()))",
      "bag.size(tazuna.history(own.shared, orders()))",
      [
        "desk.always.all_is_as_told",
      ],
    ),
    parts("duration.hours(told.other)", "duration.hours(told.n)", [
      "desk.deadlines.ordered_is_told.by",
    ]),
    parts("said(past, answers(), told) },", "said(past, news(), told) },", [
      "office.deadlines.news_is_answered.done",
    ]),
    parts(
      "data.seen }, at_most: 4),
      tazuna.limit(of: fn(data: Data) { data.counts }",
      "data.counts }, at_most: 4),
      tazuna.limit(of: fn(data: Data) { data.seen }",
      ["small.limits"],
    ),
  ]
}

/// What Gleam still takes with a warning, which the build of dev/ would not pass.
const deprecated =
  "
pub fn piped_to_what_a_call_gives() {
  10 |> adder(5)
}
"

fn with_deprecated(module: String, text: String) -> String {
  case module {
    "corpus/everyday" -> text <> deprecated
    _ -> text
  }
}

const nothing = "  panic as \"tazuna's functions run only in the engine\"\n}"

/// The module with a call of `runs` for each function that does nothing.
fn running(module: String, text: String) -> String {
  let assert Ok(short) = string.split(module, "/") |> list.last
  text
  |> string.split("\npub fn ")
  |> list.map(fn(part) {
    case string.contains(part, nothing), string.split_once(part, "(") {
      True, Ok(#(name, _)) ->
        "\n@external(erlang, \"runs\", \""
        <> short
        <> "_"
        <> name
        <> "\")\npub fn "
        <> part
      _, _ -> "\npub fn " <> part
    }
  })
  |> string.concat
  |> string.drop_start(string.length("\npub fn "))
}

/// The module with each function that returns a part of a spec saying its own
/// name, as the engine names the part.
fn naming(text: String) -> String {
  let in = fn(text, before) {
    let assert [first, ..rest] = string.split(text, before)
    list.map(rest, fn(function) {
      let assert Ok(#(name, _)) = string.split_once(function, "(")
      let assert Ok(#(says, body)) = string.split_once(function, " {\n")
      let assert Ok(#(body, rest)) = string.split_once(body, "\n}")
      let is_part =
        list.any(["Topic", "Rule", "Deadline", "Input", "Model"], fn(part) {
          string.starts_with(says, name <> "() -> " <> part)
        })
      case is_part {
        True ->
          says
          <> " {\n  named(\""
          <> name
          <> "\", {\n"
          <> body
          <> "\n  })\n}"
          <> rest
        False -> function
      }
    })
    |> list.prepend(first)
    |> string.join(before)
  }
  let named =
    "\n@external(erlang, \"runs\", \"named\")
fn named(name: String, part: a) -> a\n"
  text |> in("\npub fn ") |> in("\nfn ") <> named
}

const toml =
  "name = \"meaning\"
version = \"0.0.0\"

[dependencies]
gleam_stdlib = { path = \"../packages/gleam_stdlib\" }
"

fn main_of(modules: List(String)) -> String {
  "@external(erlang, \"runs\", \"main\")
fn run(modules: List(String)) -> Nil

pub fn main() -> Nil {
  run([\"" <> string.join(modules, "\", \"") <> "\"])
}
"
}

fn write_project() -> Nil {
  let to = "build/meaning/"
  let assert Ok(Nil) = simplifile.create_directory_all(to <> "src/corpus")
  let assert Ok(Nil) = simplifile.create_directory_all(to <> "src/tazuna")
  let write = fn(path, text) {
    let assert Ok(Nil) = simplifile.write(to <> path, text)
    Nil
  }
  let read = fn(path) {
    let assert Ok(text) = simplifile.read(path)
    text
  }
  let assert Ok(files) = simplifile.read_directory("src/tazuna")
  let language =
    files
    |> list.filter(string.ends_with(_, ".gleam"))
    |> list.map(fn(f) { "tazuna/" <> string.drop_end(f, 6) })
  list.each(["tazuna", ..language], fn(m) {
    let path = "src/" <> m <> ".gleam"
    write(path, running(m, read(path)))
  })
  list.each(["corpus/other", ..modules], fn(m) {
    let text = with_deprecated(m, read("dev/" <> m <> ".gleam"))
    let text = case m {
      "corpus/parts" -> naming(text)
      _ -> text
    }
    write("src/" <> m <> ".gleam", text)
  })
  write("src/runs.erl", read("dev/runs.erl"))
  write("src/meaning.gleam", main_of(modules))
  write("gleam.toml", toml)
}

fn changed(source: Source, wrong: Wrong) -> Source {
  case source.module == wrong.module, string.split(source.text, wrong.old) {
    False, _ -> source
    True, [before, after] ->
      Source(..source, text: before <> wrong.new <> after)
    True, _ -> panic as { "not in one place: " <> wrong.old }
  }
}

fn program(find: fn(String) -> Result(Source, Nil), root: String) -> String {
  case syntax.read(find, root) {
    Ok(program) -> program <> "\n"
    Error(findings) -> panic as string.inspect(findings)
  }
}

pub fn main() -> Nil {
  write_project()
  let find = project.find(["src", "dev"])
  let find = fn(module) {
    use source <- result.map(find(module))
    Source(..source, text: with_deprecated(module, source.text))
  }
  let right = list.map(modules, program(find, _))
  let assert Ok(Nil) =
    simplifile.write("build/meaning.jsonl", string.concat(right))
  let wrong =
    list.map(wrongs(), fn(w) {
      let find = fn(module) { find(module) |> result.map(changed(_, w)) }
      program(find, w.module)
    })
  let assert Ok(Nil) =
    simplifile.write("build/meaning.wrong.jsonl", string.concat(wrong))
  // The functions that differ, a line for each wrong program.
  let seen =
    list.map(wrongs(), fn(w) {
      string.join(list.map(w.seen, fn(f) { w.module <> "." <> f }), " ") <> "\n"
    })
  let assert Ok(Nil) =
    simplifile.write("build/meaning.wrong.txt", string.concat(seen))
  io.println("the corpus is written")
}
