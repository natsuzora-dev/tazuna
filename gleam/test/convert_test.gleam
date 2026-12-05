import glance
import gleam/list
import gleam/option.{None, Some}
import gleam/string
import simplifile
import tazuna/internal/convert.{Source}
import tazuna/internal/ir
import tazuna/internal/kind.{type Restricted}
import tazuna/internal/names

fn corpus() -> List(convert.Source) {
  ["shapes", "main"]
  |> list.map(fn(name) {
    let path = "test/corpus/" <> name <> ".gleam"
    let assert Ok(text) = simplifile.read(path)
    Source("corpus/" <> name, path, text)
  })
}

fn reading(
  sources: List(convert.Source),
) -> fn(String) -> Result(convert.Source, Nil) {
  fn(module) { list.find(sources, fn(s) { s.module == module }) }
}

fn convert_text(
  text: String,
) -> Result(ir.Program(ir.Ty), List(convert.Finding)) {
  convert.convert(reading([Source("m", "src/m.gleam", text)]), "m")
}

/// Converts the corpus, which also prints every module back and compares, and
/// leaves the IR where scripts/check hands it to the engine.
pub fn corpus_converts_and_prints_back_test() {
  let assert Ok(program) = convert.convert(reading(corpus()), "corpus/main")
  let assert Ok(_) =
    simplifile.write("build/corpus.ir.json", convert.ir_text(program))
}

pub fn round_trip_catches_a_same_type_label_swap_test() {
  let assert Ok(program) = convert.convert(reading(corpus()), "corpus/main")
  let assert [_, main] = corpus()
  let assert Ok(ast) = glance.module(main.text)
  let swapped =
    list.map(program.functions, fn(f) {
      case f.name, f.body.node {
        "corpus/main.generics", ir.Block([ir.Let(at, p, a, value), ..rest]) -> {
          let assert ir.Ctor(t, v, [ir.Labelled(l1, x), ir.Labelled(l2, y)]) =
            value.node
          let value =
            ir.Expr(
              ..value,
              node: ir.Ctor(t, v, [ir.Labelled(l2, x), ir.Labelled(l1, y)]),
            )
          ir.Function(
            ..f,
            body: ir.Expr(
              ..f.body,
              node: ir.Block([ir.Let(at, p, a, value), ..rest]),
            ),
          )
        }
        _, _ -> f
      }
    })
  let imports = names.imports("corpus/main", ast.imports)
  let check = fn(functions) {
    convert.round_trip_module(
      ir.Program(..program, functions:),
      "corpus/main",
      imports,
      ast,
    )
  }
  assert check(program.functions) == Ok(Nil)
  assert check(swapped) == Error("function generics prints back differently")
}

pub fn ir_json_escapes_control_characters_test() {
  let assert Ok(program) = convert.convert(reading(corpus()), "corpus/main")
  let text = convert.ir_text(program)
  assert !string.contains(text, "\t")
  assert string.contains(text, "tab\\traw")
}

fn example(k: Restricted) -> #(String, Int) {
  case k {
    kind.UnreadSyntax -> #("pub fn f() -> Int {\n  1 +\n}", 3)
    kind.IllTyped -> #("pub fn f() -> Int {\n  1 + \"one\"\n}", 2)
    kind.Float -> #("pub fn f() -> Int {\n  let _ = 1.5\n  2\n}", 2)
    kind.BitArray -> #("pub fn f() -> Int {\n  let _ = <<1>>\n  1\n}", 2)
    kind.Panic -> #("pub fn f() -> Int {\n  panic\n}", 2)
    kind.Todo -> #("pub fn f() -> Int {\n  todo\n}", 2)
    kind.Echo -> #("pub fn f() -> Int {\n  echo 1\n}", 2)
    kind.LetAssert -> #(
      "pub fn f(o: Result(Int, Nil)) -> Int {\n  let assert Ok(x) = o\n  x\n}",
      2,
    )
    kind.Assert -> #("pub fn f() -> Int {\n  assert 1 == 1\n  2\n}", 2)
    kind.ListSpread -> #(
      "pub fn f(xs: List(Int)) -> List(Int) {\n  [1, ..xs]\n}",
      2,
    )
    kind.ListPattern -> #(
      "pub fn f(xs: List(Int)) -> Int {\n  case xs {\n    [] -> 0\n    _ -> 1\n  }\n}",
      3,
    )
    kind.StringPrefixPattern -> #(
      "pub fn f(s: String) -> Int {\n  case s {\n    \"a\" <> _ -> 1\n    _ -> 0\n  }\n}",
      3,
    )
    kind.External -> #(
      "@external(javascript, \"./x.mjs\", \"f\")\npub fn f() -> Int",
      2,
    )
    kind.ForeignFunction -> #(
      "import gleam/int\n\npub fn f() -> String {\n  int.to_string(1)\n}",
      4,
    )
    kind.ForeignType -> #(
      "import gleam/dict\n\npub fn f(d: dict.Dict(Int, Int)) -> Int {\n  1\n}",
      3,
    )
    kind.Recursion -> #(
      "pub fn f(n: Int) -> Int {\n  g(n)\n}\n\npub fn g(n: Int) -> Int {\n  f(n)\n}",
      2,
    )
    kind.RecursiveType -> #(
      "pub type Tree {\n  Leaf\n  Node(Forest)\n}\n\npub type Forest {\n  Forest(trees: List(Tree))\n}",
      1,
    )
    kind.ShadowedImport -> #(
      "import gleam/int.{to_string}\n\npub fn to_string() -> Int {\n  1\n}",
      3,
    )
    kind.MixedReference -> #(
      "import gleam/option.{type Option, Some}\n\npub fn f() -> Option(Int) {\n  option.Some(1)\n}",
      4,
    )
    kind.MultiVariantUpdate -> #(
      "pub type S {\n  A(n: Int)\n  B(n: Int)\n}\n\npub fn f(s: S) -> S {\n  case s {\n    A(..) as a -> A(..a, n: 1)\n    _ -> s\n  }\n}",
      8,
    )
    kind.VariantField -> #(
      "pub type S {\n  A(n: Int, m: Int)\n  B(n: Int)\n}\n\npub fn f(s: S) -> Int {\n  case s {\n    A(..) as a -> a.m\n    _ -> 0\n  }\n}",
      8,
    )
    kind.ConstructorValue -> #(
      "pub type P {\n  P(a: Int, b: Int)\n}\n\npub fn f() -> P {\n  1 |> P(2)\n}",
      6,
    )
    kind.AnnotationNeeded -> #("pub fn f(x) -> Int {\n  1\n}", 1)
    kind.RootSpec -> #(
      "import tazuna\n\npub fn spec(s: tazuna.Spec) -> tazuna.Spec {\n  s\n}",
      3,
    )
  }
}

pub fn each_restricted_kind_is_found_where_it_is_written_test() {
  list.each(kind.restricted, fn(k) {
    let #(text, line) = example(k)
    let assert Error(findings) = convert_text(text)
    let found =
      list.map(findings, fn(f) {
        let assert convert.Finding(found, "src/m.gleam", option_at, _) = f
        #(kind.name(found), case option_at {
          Some(at) -> at.line
          None -> 0
        })
      })
    assert found == [#(kind.name(kind.Restricted(k)), line)]
  })
}

pub fn a_type_alias_that_holds_itself_is_a_recursive_type_test() {
  let text =
    "pub type Loop =\n  List(Pair)\n\npub type Pair =\n  #(Int, Loop)\n\npub type Holder {\n  Holder(loop: Loop)\n}"
  let assert Error([f]) = convert_text(text)
  assert f
    == convert.Finding(
      kind.Restricted(kind.RecursiveType),
      "src/m.gleam",
      Some(ir.At(1, 1)),
      "recursive type: m.Loop -> m.Pair -> m.Loop; a spec walks values without recursion, so keep the nested values in a table keyed by an id",
    )
}

pub fn a_type_written_with_the_wrong_number_of_arguments_is_ill_typed_test() {
  let text =
    "pub type Pair(a) =\n  #(a, a)\n\npub type Holder {\n  Holder(items: List(Int, Int), pair: Pair)\n}"
  let assert Error([f]) = convert_text(text)
  assert f
    == convert.Finding(
      kind.Restricted(kind.IllTyped),
      "src/m.gleam",
      Some(ir.At(5, 17)),
      "List takes 1 type arguments, given 2",
    )
}

pub fn a_name_or_label_defined_twice_is_ill_typed_test() {
  let text =
    "pub type T {\n  A(x: Int, x: Int)\n}\n\npub type T =\n  Int\n\npub type U {\n  A\n}\n\npub fn f(a x: Int, a y: Int) -> Int {\n  x + y\n}"
  let assert Error(findings) = convert_text(text)
  assert list.map(findings, fn(f) { #(kind.name(f.kind), f.at, f.message) })
    == [
      #("Restricted.illTyped", Some(ir.At(1, 1)), "A has the label x twice"),
      #(
        "Restricted.illTyped",
        Some(ir.At(5, 1)),
        "type T is defined twice in this module",
      ),
      #(
        "Restricted.illTyped",
        Some(ir.At(8, 1)),
        "A is defined twice in this module",
      ),
      #("Restricted.illTyped", Some(ir.At(12, 1)), "f has the label a twice"),
    ]
}

pub fn a_constant_whose_written_type_has_a_type_variable_needs_its_type_test() {
  let text = "pub const empty: List(a) = []"
  let assert Error([f]) = convert_text(text)
  assert kind.name(f.kind) == "Restricted.annotationNeeded"
  assert f.at == Some(ir.At(1, 1))
}

pub fn a_constant_whose_value_leaves_its_type_open_needs_its_type_test() {
  let text = "pub const empty = []"
  let assert Error([f]) = convert_text(text)
  assert kind.name(f.kind) == "Restricted.annotationNeeded"
  assert f.at == Some(ir.At(1, 1))
}

pub fn findings_print_in_source_order_test() {
  let text =
    "pub fn a() -> Int {\n  panic\n}\n\npub fn b() -> Int {\n  todo\n}\n\npub fn c() -> Int {\n  echo 1\n}"
  let assert Error(findings) = convert_text(text)
  assert list.map(findings, fn(f) { f.at })
    == [Some(ir.At(2, 3)), Some(ir.At(6, 3)), Some(ir.At(10, 3))]
}

pub fn a_finding_is_one_json_line_test() {
  let text = "pub fn f() -> Int {\n  panic\n}"
  let assert Error([f]) = convert_text(text)
  assert convert.finding_line(f)
    == "{\"kind\":\"Restricted.panic\",\"file\":\"src/m.gleam\",\"line\":2,\"col\":3,\"message\":\"panic: a spec names its failures as rejections\"}"
}

pub fn tazuna_functions_besides_built_ins_are_foreign_test() {
  let text = "import tazuna\n\npub fn f() -> Nil {\n  tazuna.main()\n}"
  let assert Error([f]) = convert_text(text)
  assert kind.name(f.kind) == "Restricted.foreignFunction"
  assert f.at == Some(ir.At(4, 3))
}
