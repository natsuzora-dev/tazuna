//// glance's tree as Gleam text, so that what was read can be read again and
//// compared. It adds no braces: a tree that needs some prints as another.

import glance as g
import gleam/int
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/string

pub fn module(m: g.Module) -> String {
  [
    list.map(m.imports, fn(d) { import_(d.definition) }),
    list.map(m.type_aliases, fn(d) {
      let a = d.definition
      "type " <> applied(a.name, a.parameters) <> " = " <> type_(a.aliased)
    }),
    list.map(m.custom_types, fn(d) { custom_type(d.definition) }),
    list.map(m.constants, fn(d) {
      let c = d.definition
      "const " <> c.name <> annotated(c.annotation) <> " = " <> expr(c.value)
    }),
    list.map(m.functions, fn(d) { function(d.definition) }),
  ]
  |> list.flat_map(list.reverse)
  |> string.join("\n\n")
}

fn commas(items: List(String)) -> String {
  string.join(items, ", ")
}

fn applied(head: String, args: List(String)) -> String {
  case args {
    [] -> head
    _ -> head <> "(" <> commas(args) <> ")"
  }
}

fn maybe(value: Option(a), show: fn(a) -> String) -> String {
  case value {
    Some(x) -> show(x)
    None -> ""
  }
}

fn named(name: g.AssignmentName) -> String {
  case name {
    g.Named(n) -> n
    g.Discarded(n) -> "_" <> n
  }
}

fn qualified(module: Option(String), name: String) -> String {
  maybe(module, fn(m) { m <> "." }) <> name
}

fn import_(i: g.Import) -> String {
  let names = fn(prefix, items: List(g.UnqualifiedImport)) {
    list.map(items, fn(u) {
      prefix <> u.name <> maybe(u.alias, fn(a) { " as " <> a })
    })
  }
  let unqualified =
    list.append(
      names("type ", i.unqualified_types),
      names("", i.unqualified_values),
    )
  "import "
  <> i.module
  <> case unqualified {
    [] -> ""
    _ -> ".{" <> commas(unqualified) <> "}"
  }
  <> maybe(i.alias, fn(a) { " as " <> named(a) })
}

fn custom_type(t: g.CustomType) -> String {
  let opaque_ = case t.opaque_ {
    True -> "pub opaque type "
    False -> "type "
  }
  let variant = fn(v: g.Variant) {
    applied(
      v.name,
      list.map(v.fields, fn(f) {
        case f {
          g.LabelledVariantField(item, label) -> label <> ": " <> type_(item)
          g.UnlabelledVariantField(item) -> type_(item)
        }
      }),
    )
  }
  opaque_
  <> applied(t.name, t.parameters)
  <> case t.variants {
    [] -> ""
    _ -> " {\n" <> string.join(list.map(t.variants, variant), "\n") <> "\n}"
  }
}

fn function(f: g.Function) -> String {
  "fn "
  <> f.name
  <> "("
  <> commas(
    list.map(f.parameters, fn(p) {
      maybe(p.label, fn(l) { l <> " " }) <> named(p.name) <> annotated(p.type_)
    }),
  )
  <> ")"
  <> returned(f.return)
  <> block(f.body)
}

fn returned(t: Option(g.Type)) -> String {
  maybe(t, fn(t) { " -> " <> type_(t) }) <> " "
}

fn annotated(t: Option(g.Type)) -> String {
  maybe(t, fn(t) { ": " <> type_(t) })
}

fn type_(t: g.Type) -> String {
  case t {
    g.NamedType(_, name, module, args) ->
      applied(qualified(module, name), list.map(args, type_))
    g.TupleType(_, items) -> "#(" <> commas(list.map(items, type_)) <> ")"
    g.FunctionType(_, takes, gives) ->
      "fn(" <> commas(list.map(takes, type_)) <> ") -> " <> type_(gives)
    g.VariableType(_, name) -> name
    g.HoleType(_, name) -> "_" <> name
  }
}

fn block(statements: List(g.Statement)) -> String {
  "{\n" <> string.join(list.map(statements, statement), "\n") <> "\n}"
}

fn statement(s: g.Statement) -> String {
  case s {
    g.Use(_, patterns, function) ->
      "use "
      <> commas(
        list.map(patterns, fn(p) {
          pattern(p.pattern) <> annotated(p.annotation)
        }),
      )
      <> " <- "
      <> expr(function)
    g.Assignment(_, kind, p, annotation, value) -> {
      let #(word, message) = case kind {
        g.Let -> #("let ", None)
        g.LetAssert(message) -> #("let assert ", message)
      }
      word
      <> pattern(p)
      <> annotated(annotation)
      <> " = "
      <> expr(value)
      <> said(message)
    }
    g.Assert(_, x, message) -> "assert " <> expr(x) <> said(message)
    g.Expression(x) -> expr(x)
  }
}

fn said(message: Option(g.Expression)) -> String {
  maybe(message, fn(m) { " as " <> expr(m) })
}

fn expr(e: g.Expression) -> String {
  case e {
    g.Int(_, text) | g.Float(_, text) | g.Variable(_, text) -> text
    g.String(_, text) -> "\"" <> text <> "\""
    // `- 1` is a negation; `-1` would be a literal.
    g.NegateInt(_, x) -> "- " <> expr(x)
    g.NegateBool(_, x) -> "!" <> expr(x)
    g.Block(_, statements) -> block(statements)
    g.Panic(_, message) -> "panic" <> said(message)
    g.Todo(_, message) -> "todo" <> said(message)
    g.Tuple(_, items) -> "#(" <> commas(list.map(items, expr)) <> ")"
    g.List(_, items, rest) ->
      "["
      <> commas(list.append(
        list.map(items, expr),
        option.values([option.map(rest, fn(r) { ".." <> expr(r) })]),
      ))
      <> "]"
    g.Fn(_, params, return, body) ->
      "fn("
      <> commas(list.map(params, fn(p) { named(p.name) <> annotated(p.type_) }))
      <> ")"
      <> returned(return)
      <> block(body)
    g.RecordUpdate(_, module, name, record, fields) ->
      qualified(module, name)
      <> "("
      <> commas([
        ".." <> expr(record),
        ..list.map(fields, fn(f) {
          f.label <> ":" <> maybe(f.item, fn(x) { " " <> expr(x) })
        })
      ])
      <> ")"
    g.FieldAccess(_, x, label) -> expr(x) <> "." <> label
    g.Call(_, f, args) ->
      expr(f) <> "(" <> commas(list.map(args, field(_, expr))) <> ")"
    g.TupleIndex(_, x, index) -> expr(x) <> "." <> int.to_string(index)
    g.FnCapture(_, label, f, before, after) ->
      expr(f)
      <> "("
      <> commas(
        list.flatten([
          list.map(before, field(_, expr)),
          [maybe(label, fn(l) { l <> ": " }) <> "_"],
          list.map(after, field(_, expr)),
        ]),
      )
      <> ")"
    g.BitString(_, segments) -> bits(segments, expr, expr)
    g.Case(_, subjects, clauses) ->
      "case "
      <> commas(list.map(subjects, expr))
      <> " {\n"
      <> string.join(list.map(clauses, clause), "\n")
      <> "\n}"
    g.BinaryOperator(_, op, left, right) ->
      expr(left) <> " " <> operator(op) <> " " <> expr(right)
    g.Echo(_, x, message) ->
      "echo" <> maybe(x, fn(x) { " " <> expr(x) }) <> said(message)
  }
}

fn clause(c: g.Clause) -> String {
  string.join(
    list.map(c.patterns, fn(row) { commas(list.map(row, pattern)) }),
    " | ",
  )
  <> maybe(c.guard, fn(x) { " if " <> expr(x) })
  <> " -> "
  <> expr(c.body)
}

fn field(f: g.Field(a), show: fn(a) -> String) -> String {
  case f {
    g.LabelledField(label, _, item) -> label <> ": " <> show(item)
    g.ShorthandField(label, _) -> label <> ":"
    g.UnlabelledField(item) -> show(item)
  }
}

fn pattern(p: g.Pattern) -> String {
  case p {
    g.PatternInt(_, text) | g.PatternFloat(_, text) -> text
    g.PatternVariable(_, text) -> text
    g.PatternString(_, text) -> "\"" <> text <> "\""
    g.PatternDiscard(_, name) -> "_" <> name
    g.PatternTuple(_, items) -> "#(" <> commas(list.map(items, pattern)) <> ")"
    g.PatternList(_, items, tail) ->
      "["
      <> commas(list.append(
        list.map(items, pattern),
        option.values([option.map(tail, fn(t) { ".." <> pattern(t) })]),
      ))
      <> "]"
    g.PatternAssignment(_, inner, name) -> pattern(inner) <> " as " <> name
    g.PatternConcatenate(_, prefix, name, rest) ->
      "\""
      <> prefix
      <> "\""
      <> maybe(name, fn(n) { " as " <> named(n) })
      <> " <> "
      <> named(rest)
    g.PatternBitString(_, segments) -> bits(segments, pattern, size)
    g.PatternVariant(_, module, name, args, spread) ->
      applied(
        qualified(module, name),
        list.append(list.map(args, field(_, pattern)), case spread {
          True -> [".."]
          False -> []
        }),
      )
  }
}

fn size(s: g.BitArraySize) -> String {
  case s {
    g.BitArraySizeInt(_, text) | g.BitArraySizeVariable(_, text) -> text
    g.BitArraySizeBinaryOperator(_, op, left, right) ->
      size(left)
      <> case op {
        g.BitArraySizeAdd -> " + "
        g.BitArraySizeSubtract -> " - "
        g.BitArraySizeMultiply -> " * "
        g.BitArraySizeDivide -> " / "
        g.BitArraySizeRemainder -> " % "
      }
      <> size(right)
    g.BitArraySizeBlock(_, inner) -> "{ " <> size(inner) <> " }"
  }
}

fn bits(
  segments: List(#(a, List(g.BitStringSegmentOption(b)))),
  show: fn(a) -> String,
  size: fn(b) -> String,
) -> String {
  let option = fn(o) {
    case o {
      g.BytesOption -> "bytes"
      g.IntOption -> "int"
      g.FloatOption -> "float"
      g.BitsOption -> "bits"
      g.Utf8Option -> "utf8"
      g.Utf16Option -> "utf16"
      g.Utf32Option -> "utf32"
      g.Utf8CodepointOption -> "utf8_codepoint"
      g.Utf16CodepointOption -> "utf16_codepoint"
      g.Utf32CodepointOption -> "utf32_codepoint"
      g.SignedOption -> "signed"
      g.UnsignedOption -> "unsigned"
      g.BigOption -> "big"
      g.LittleOption -> "little"
      g.NativeOption -> "native"
      g.SizeValueOption(x) -> "size(" <> size(x) <> ")"
      g.SizeOption(n) -> int.to_string(n)
      g.UnitOption(n) -> "unit(" <> int.to_string(n) <> ")"
    }
  }
  "<<"
  <> commas(
    list.map(segments, fn(s) {
      show(s.0)
      <> case s.1 {
        [] -> ""
        options -> ":" <> string.join(list.map(options, option), "-")
      }
    }),
  )
  <> ">>"
}

pub fn operator(op: g.BinaryOperator) -> String {
  case op {
    g.And -> "&&"
    g.Or -> "||"
    g.Eq -> "=="
    g.NotEq -> "!="
    g.LtInt -> "<"
    g.LtEqInt -> "<="
    g.LtFloat -> "<."
    g.LtEqFloat -> "<=."
    g.GtEqInt -> ">="
    g.GtInt -> ">"
    g.GtEqFloat -> ">=."
    g.GtFloat -> ">."
    g.Pipe -> "|>"
    g.AddInt -> "+"
    g.AddFloat -> "+."
    g.SubInt -> "-"
    g.SubFloat -> "-."
    g.MultInt -> "*"
    g.MultFloat -> "*."
    g.DivInt -> "/"
    g.DivFloat -> "/."
    g.RemainderInt -> "%"
    g.Concatenate -> "<>"
  }
}
