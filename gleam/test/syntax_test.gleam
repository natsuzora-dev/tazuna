import glance as g
import gleam/list
import gleam/option.{None}
import gleam/string
import simplifile
import tazuna/internal/syntax.{Source, Unread}

fn read(text: String) -> Result(String, List(syntax.Finding)) {
  syntax.read(fn(m) { Ok(Source(m, m <> ".gleam", True, text)) }, "m")
}

fn tree(text: String) -> g.Module {
  let assert Ok(tree) = g.module(text) as text
  tree
}

/// The specs, the corpus, and all of the standard library.
pub fn every_module_reads_back_test() {
  let dirs = ["src", "dev", "test", "../test/wrong/src", "build/packages"]
  let files =
    list.flat_map(dirs, fn(dir) {
      let assert Ok(files) = simplifile.get_files(dir)
      list.filter(files, string.ends_with(_, ".gleam"))
    })
  assert list.length(files) > 100
  let unlike =
    list.filter(files, fn(path) {
      let assert Ok(text) = simplifile.read(path)
      case g.module(text) {
        Ok(tree) -> !syntax.reads_back(tree)
        Error(_) -> True
      }
    })
  assert unlike == []
}

/// Where leaving out a brace, a label or a hole makes another tree.
pub fn odd_texts_read_back_test() {
  let texts = [
    "fn f(a, b) { { a + b } * 2 - { a - { b - 1 } } }",
    "fn f(a) { !{ a && !a } || { a || { a && a } } }",
    "fn f(a) { -{ a } - -1 }",
    "fn f(a: _, b: _some) -> List(_) { #(a, b).0 }",
    "fn f(a) { { a |> g(1, _) } |> h(x: _, y: 2) }",
    "fn f(a) { { fn(x) { x } }(a) }",
    "fn f(a) { { a.b }.c.0.1 }",
    "fn f(a) { R(..a, b:, c: 1) }",
    "fn f(a) { case a { [\"x\" as y <> z, ..] | [y, z] if y == z -> 1 _ -> 2 } }",
    "fn f(a) { use x, #(y, _) <- g(a) x + y }",
    "fn f(a) { let assert Ok(x) as y = a as \"no\" x }",
    "fn f(a) { <<a:size(8)-unit(2), \"b\":utf8>> }",
    "fn f() { \"\\\"\\\\\\u{1F600}\" }",
    "pub opaque type T(a) { A(x: a, fn(a) -> T(a)) B }",
    "type P = #(Int, fn() -> Nil)",
    "const a = [1, ..b] const c = m.D(x: 1)",
  ]
  assert list.filter(texts, fn(t) { !syntax.reads_back(tree(t)) }) == []
}

pub fn another_tree_is_seen_test() {
  let tree = tree("fn f() { x }")
  let assert [g.Definition(definition: f, ..)] = tree.functions
  let misnamed =
    g.Function(..f, body: [g.Expression(g.Variable(f.location, "1"))])
  assert !syntax.reads_back(
    g.Module(..tree, functions: [g.Definition([], misnamed)]),
  )
  let cut = g.Function(..f, return: None, name: "f g")
  assert !syntax.reads_back(
    g.Module(..tree, functions: [g.Definition([], cut)]),
  )
}

pub fn what_glance_does_not_read_has_a_place_test() {
  assert read("fn f() { 1 +") == Error([Unread("m.gleam", 12)])
  assert read("// \u{E9}\nfn f() { ) }") == Error([Unread("m.gleam", 15)])
}

pub fn each_unread_module_is_told_test() {
  let find = fn(m) {
    case m {
      "m" -> Ok(Source("m", "m.gleam", True, "import a\nimport b\nimport c"))
      "c" -> Error(Nil)
      _ -> Ok(Source(m, m <> ".gleam", True, "fn f() { ) }"))
    }
  }
  assert syntax.read(find, "m")
    == Error([Unread("a.gleam", 9), Unread("b.gleam", 9)])
}

pub fn any_text_is_written_as_json_test() {
  let assert Ok(json) = read("const a = \"\u{1}\\\"\u{FE0F}\t\"")
  assert string.contains(json, "\"\\u0001\\\\\\\"\u{FE0F}\\t\"")
}
