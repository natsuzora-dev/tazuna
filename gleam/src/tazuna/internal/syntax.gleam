//// Reads a spec's modules and writes their trees for Lean. It knows Gleam's
//// syntax and nothing of what a spec means: every name and type is Lean's to
//// find, and every finding but the ones here.

import glance as g
import gleam/bit_array
import gleam/bool
import gleam/dict.{type Dict}
import gleam/int
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/result
import gleam/string
import gleam/string_tree.{type StringTree}
import tazuna/internal/print

/// A module's text. `own` is one the author wrote, where any other is of a
/// package that the spec uses.
pub type Source {
  Source(module: String, path: String, own: Bool, text: String)
}

pub type Finding {
  /// glance does not read the text from this byte on.
  Unread(path: String, byte: Int)
  /// The tree printed and read again is another tree.
  Misread(path: String)
}

pub fn read(
  find: fn(String) -> Result(Source, Nil),
  root: String,
) -> Result(String, List(Finding)) {
  let modules =
    gather(find, [root], dict.new()) |> dict.values |> result.partition
  case modules {
    #(modules, []) ->
      Ok(
        object([#("modules", array(modules)), #("root", quote(root))])
        |> string_tree.to_string,
      )
    #(_, findings) -> Error(list.reverse(findings))
  }
}

/// Reads the modules in rounds, each round at once: the root, what it imports,
/// what those import.
fn gather(
  find: fn(String) -> Result(Source, Nil),
  names: List(String),
  done: Dict(String, Result(StringTree, Finding)),
) -> Dict(String, Result(StringTree, Finding)) {
  let new =
    list.filter(list.unique(names), fn(name) { !dict.has_key(done, name) })
  use <- bool.guard(new == [], done)
  // What gleam build found and this did not is Lean's to say, where a spec
  // uses it.
  let round =
    at_once(new, fn(name) { result.map(find(name), written) })
    |> list.zip(new, _)
    |> list.filter_map(fn(one) {
      result.map(one.1, fn(read) { #(one.0, read) })
    })
  let imported = list.flat_map(round, fn(one) { one.1.1 })
  let done =
    list.fold(round, done, fn(done, one) { dict.insert(done, one.0, one.1.0) })
  gather(find, imported, done)
}

fn written(source: Source) -> #(Result(StringTree, Finding), List(String)) {
  case parse(source) {
    Error(finding) -> #(Error(finding), [])
    Ok(tree) -> #(
      Ok(module(source, tree)),
      list.map(tree.imports, fn(d) { d.definition.module }),
    )
  }
}

@external(erlang, "tazuna_launch_ffi", "at_once")
fn at_once(each: List(a), do: fn(a) -> b) -> List(b)

fn parse(source: Source) -> Result(g.Module, Finding) {
  case g.module(source.text) {
    Error(g.UnexpectedEndOfInput) ->
      Error(Unread(source.path, bit_array.byte_size(<<source.text:utf8>>)))
    Error(g.UnexpectedToken(_, at)) ->
      Error(Unread(source.path, at.byte_offset))
    Ok(tree) ->
      // A package's module is not the author's to change, and most of it is
      // never used, so only the author's are checked.
      case !source.own || reads_back(tree) {
        True -> Ok(on_erlang(tree))
        False -> Error(Misread(source.path))
      }
  }
}

pub fn reads_back(tree: g.Module) -> Bool {
  case g.module(print.module(tree)) {
    Ok(again) -> without_places(again) == without_places(tree)
    Error(_) -> False
  }
}

/// A module without places, and without what is not printed: visibility and
/// attributes.
fn without_places(m: g.Module) -> String {
  #(
    plain(m.imports, fn(x) { x }),
    plain(m.custom_types, fn(t) {
      g.CustomType(
        ..t,
        publicity: g.Private,
        variants: list.map(t.variants, fn(v) { g.Variant(..v, attributes: []) }),
      )
    }),
    plain(m.type_aliases, fn(t) { g.TypeAlias(..t, publicity: g.Private) }),
    plain(m.constants, fn(c) { g.Constant(..c, publicity: g.Private) }),
    plain(m.functions, fn(f) { g.Function(..f, publicity: g.Private) }),
  )
  |> string.inspect
  |> without_spans
}

fn plain(definitions: List(g.Definition(a)), change: fn(a) -> a) -> List(a) {
  list.map(definitions, fn(d) { change(d.definition) })
}

fn without_spans(text: String) -> String {
  case string.split(text, "Span(") {
    [first, ..rest] ->
      string.concat([
        first,
        ..list.map(rest, fn(piece) {
          case string.split_once(piece, ")") {
            Ok(#(_, after)) -> after
            Error(Nil) -> piece
          }
        })
      ])
    [] -> text
  }
}

/// The module as Gleam builds it for Erlang, whose meaning a spec has: without
/// what `@target` gives to another target.
fn on_erlang(m: g.Module) -> g.Module {
  g.Module(
    imports: built(m.imports),
    custom_types: built(m.custom_types),
    type_aliases: built(m.type_aliases),
    constants: built(m.constants),
    functions: built(m.functions),
  )
}

fn built(definitions: List(g.Definition(a))) -> List(g.Definition(a)) {
  list.filter(definitions, fn(d) {
    list.all(d.attributes, fn(a) {
      case a.name, a.arguments {
        "target", [g.Variable(_, target)] -> target == "erlang"
        _, _ -> True
      }
    })
  })
}

// The tree as JSON: each node is a list of its kind, where it starts and ends
// in bytes, and its parts.

/// A name of Gleam's, which has nothing that JSON writes another way.
fn quote(name: String) -> StringTree {
  string_tree.from_strings(["\"", name, "\""])
}

pub fn json(text: String) -> String {
  string_tree.to_string(escaped(text))
}

fn escaped(text: String) -> StringTree {
  let plain =
    text
    |> bytes_for("\\", "\\\\")
    |> bytes_for("\"", "\\\"")
    |> bytes_for("\n", "\\n")
    |> bytes_for("\r", "\\r")
    |> bytes_for("\t", "\\t")
    |> bytes_for("\f", "\\f")
  let found = find_bytes(plain, list.map(controls, fn(c) { c.0 }))
  let whole = case found == Nomatch {
    True -> plain
    False -> list.fold(controls, plain, fn(s, c) { bytes_for(s, c.0, c.1) })
  }
  quote(whole)
}

/// The other signs that JSON takes only by their number.
const controls = [
  #("\u{0}", "\\u0000"),
  #("\u{1}", "\\u0001"),
  #("\u{2}", "\\u0002"),
  #("\u{3}", "\\u0003"),
  #("\u{4}", "\\u0004"),
  #("\u{5}", "\\u0005"),
  #("\u{6}", "\\u0006"),
  #("\u{7}", "\\u0007"),
  #("\u{8}", "\\u0008"),
  #("\u{b}", "\\u000b"),
  #("\u{e}", "\\u000e"),
  #("\u{f}", "\\u000f"),
  #("\u{10}", "\\u0010"),
  #("\u{11}", "\\u0011"),
  #("\u{12}", "\\u0012"),
  #("\u{13}", "\\u0013"),
  #("\u{14}", "\\u0014"),
  #("\u{15}", "\\u0015"),
  #("\u{16}", "\\u0016"),
  #("\u{17}", "\\u0017"),
  #("\u{18}", "\\u0018"),
  #("\u{19}", "\\u0019"),
  #("\u{1a}", "\\u001a"),
  #("\u{1b}", "\\u001b"),
  #("\u{1c}", "\\u001c"),
  #("\u{1d}", "\\u001d"),
  #("\u{1e}", "\\u001e"),
  #("\u{1f}", "\\u001f"),
  #("\u{7f}", "\\u007f"),
]

type Everywhere {
  Global
}

/// `gleam/string.replace` leaves a quote alone that is one character with the
/// mark after it.
fn bytes_for(text: String, old: String, new: String) -> String {
  replace_bytes(text, old, new, [Global])
}

@external(erlang, "binary", "replace")
fn replace_bytes(
  in: String,
  each: String,
  with: String,
  options: List(Everywhere),
) -> String

/// Erlang gives this atom, or a pair of numbers.
type Match {
  Nomatch
}

@external(erlang, "binary", "match")
fn find_bytes(in: String, any: List(String)) -> Match

fn array(items: List(StringTree)) -> StringTree {
  string_tree.join(items, ",")
  |> string_tree.prepend("[")
  |> string_tree.append("]")
}

fn each(items: List(a), write: fn(a) -> StringTree) -> StringTree {
  array(list.map(items, write))
}

fn object(fields: List(#(String, StringTree))) -> StringTree {
  list.map(fields, fn(f) {
    string_tree.concat([quote(f.0), string_tree.from_string(":"), f.1])
  })
  |> string_tree.join(",")
  |> string_tree.prepend("{")
  |> string_tree.append("}")
}

fn number(n: Int) -> StringTree {
  string_tree.from_string(int.to_string(n))
}

fn flag(b: Bool) -> StringTree {
  case b {
    True -> string_tree.from_string("true")
    False -> string_tree.from_string("false")
  }
}

fn maybe(value: Option(a), write: fn(a) -> StringTree) -> StringTree {
  case value {
    Some(x) -> write(x)
    None -> string_tree.from_string("null")
  }
}

fn node(kind: String, at: g.Span, parts: List(StringTree)) -> StringTree {
  array([quote(kind), number(at.start), number(at.end), ..parts])
}

fn place(at: g.Span, parts: List(StringTree)) -> StringTree {
  array([number(at.start), number(at.end), ..parts])
}

fn name(n: g.AssignmentName) -> StringTree {
  case n {
    g.Named(n) -> quote(n)
    g.Discarded(n) -> quote("_" <> n)
  }
}

/// glance has them last first.
fn definitions(
  items: List(g.Definition(a)),
  write: fn(g.Definition(a)) -> StringTree,
) -> StringTree {
  each(list.reverse(items), write)
}

fn module(source: Source, m: g.Module) -> StringTree {
  let public = fn(p) { flag(p == g.Public) }
  object([
    #("name", quote(source.module)),
    #("path", escaped(source.path)),
    #("own", flag(source.own)),
    #("text", escaped(source.text)),
    #(
      "imports",
      definitions(m.imports, fn(d) {
        let i = d.definition
        let names = each(_, fn(u: g.UnqualifiedImport) {
          array([quote(u.name), maybe(u.alias, quote)])
        })
        place(i.location, [
          quote(i.module),
          maybe(i.alias, name),
          names(i.unqualified_types),
          names(i.unqualified_values),
        ])
      }),
    ),
    #(
      "types",
      definitions(m.custom_types, fn(d) {
        let t = d.definition
        place(t.location, [
          quote(t.name),
          each(t.parameters, quote),
          each(t.variants, fn(v) {
            array([
              quote(v.name),
              each(v.fields, fn(f) {
                case f {
                  g.LabelledVariantField(item, label) ->
                    array([quote(label), type_(item)])
                  g.UnlabelledVariantField(item) ->
                    array([maybe(None, quote), type_(item)])
                }
              }),
            ])
          }),
        ])
      }),
    ),
    #(
      "aliases",
      definitions(m.type_aliases, fn(d) {
        let a = d.definition
        place(a.location, [
          quote(a.name),
          each(a.parameters, quote),
          type_(a.aliased),
        ])
      }),
    ),
    #(
      "constants",
      definitions(m.constants, fn(d) {
        let c = d.definition
        place(c.location, [
          quote(c.name),
          public(c.publicity),
          maybe(c.annotation, type_),
          expr(c.value),
        ])
      }),
    ),
    #(
      "functions",
      definitions(m.functions, fn(d) {
        let f = d.definition
        place(f.location, [
          quote(f.name),
          public(f.publicity),
          flag(list.any(d.attributes, fn(a) { a.name == "external" })),
          each(f.parameters, fn(p) {
            array([maybe(p.label, quote), name(p.name), maybe(p.type_, type_)])
          }),
          maybe(f.return, type_),
          each(f.body, statement),
        ])
      }),
    ),
  ])
}

fn type_(t: g.Type) -> StringTree {
  case t {
    g.NamedType(at, n, module, args) ->
      node("named", at, [maybe(module, quote), quote(n), each(args, type_)])
    g.TupleType(at, items) -> node("tuple", at, [each(items, type_)])
    g.FunctionType(at, takes, gives) ->
      node("fn", at, [each(takes, type_), type_(gives)])
    g.VariableType(at, n) -> node("var", at, [quote(n)])
    g.HoleType(at, _) -> node("hole", at, [])
  }
}

fn statement(s: g.Statement) -> StringTree {
  case s {
    g.Use(at, patterns, function) ->
      node("use", at, [
        each(patterns, fn(p) {
          array([pattern(p.pattern), maybe(p.annotation, type_)])
        }),
        expr(function),
      ])
    g.Assignment(at, kind, p, annotation, value) ->
      node(
        case kind {
          g.Let -> "let"
          g.LetAssert(_) -> "let_assert"
        },
        at,
        [pattern(p), maybe(annotation, type_), expr(value)],
      )
    g.Assert(at, x, _) -> node("assert", at, [expr(x)])
    g.Expression(x) -> array([quote("do"), expr(x)])
  }
}

fn expr(e: g.Expression) -> StringTree {
  case e {
    g.Int(at, text) -> node("int", at, [quote(text)])
    g.Float(at, text) -> node("float", at, [quote(text)])
    g.String(at, text) -> node("string", at, [escaped(text)])
    g.Variable(at, n) -> node("var", at, [quote(n)])
    g.NegateInt(at, x) -> node("negate", at, [expr(x)])
    g.NegateBool(at, x) -> node("not", at, [expr(x)])
    g.Block(at, statements) -> node("block", at, [each(statements, statement)])
    g.Panic(at, _) -> node("panic", at, [])
    g.Todo(at, _) -> node("todo", at, [])
    g.Tuple(at, items) -> node("tuple", at, [each(items, expr)])
    g.List(at, items, rest) ->
      node("list", at, [each(items, expr), maybe(rest, expr)])
    g.Fn(at, params, return, body) ->
      node("fn", at, [
        each(params, fn(p) { array([name(p.name), maybe(p.type_, type_)]) }),
        maybe(return, type_),
        each(body, statement),
      ])
    g.RecordUpdate(at, module, n, record, fields) ->
      node("update", at, [
        maybe(module, quote),
        quote(n),
        expr(record),
        each(fields, fn(f) { array([quote(f.label), maybe(f.item, expr)]) }),
      ])
    g.FieldAccess(at, x, label) -> node("field", at, [expr(x), quote(label)])
    g.Call(at, f, args) ->
      node("call", at, [expr(f), each(args, field(_, expr))])
    g.TupleIndex(at, x, index) -> node("index", at, [expr(x), number(index)])
    g.FnCapture(at, label, f, before, after) ->
      node("capture", at, [
        maybe(label, quote),
        expr(f),
        each(before, field(_, expr)),
        each(after, field(_, expr)),
      ])
    g.BitString(at, _) -> node("bits", at, [])
    g.Case(at, subjects, clauses) ->
      node("case", at, [
        each(subjects, expr),
        each(clauses, fn(c) {
          array([
            each(c.patterns, each(_, pattern)),
            maybe(c.guard, expr),
            expr(c.body),
          ])
        }),
      ])
    g.BinaryOperator(at, op, left, right) ->
      node("binary", at, [quote(print.operator(op)), expr(left), expr(right)])
    g.Echo(at, _, _) -> node("echo", at, [])
  }
}

fn field(f: g.Field(a), write: fn(a) -> StringTree) -> StringTree {
  case f {
    g.LabelledField(label, at, item) ->
      node("label", at, [quote(label), write(item)])
    g.ShorthandField(label, at) -> node("short", at, [quote(label)])
    g.UnlabelledField(item) -> array([quote("item"), write(item)])
  }
}

fn pattern(p: g.Pattern) -> StringTree {
  case p {
    g.PatternInt(at, text) -> node("int", at, [quote(text)])
    g.PatternFloat(at, _) -> node("float", at, [])
    g.PatternString(at, text) -> node("string", at, [escaped(text)])
    g.PatternDiscard(at, _) -> node("any", at, [])
    g.PatternVariable(at, n) -> node("var", at, [quote(n)])
    g.PatternTuple(at, items) -> node("tuple", at, [each(items, pattern)])
    g.PatternList(at, items, tail) ->
      node("list", at, [each(items, pattern), maybe(tail, pattern)])
    g.PatternAssignment(at, inner, n) ->
      node("as", at, [pattern(inner), quote(n)])
    g.PatternConcatenate(at, _, _, _) -> node("prefix", at, [])
    g.PatternBitString(at, _) -> node("bits", at, [])
    g.PatternVariant(at, module, n, args, spread) ->
      node("ctor", at, [
        maybe(module, quote),
        quote(n),
        each(args, field(_, pattern)),
        flag(spread),
      ])
  }
}
