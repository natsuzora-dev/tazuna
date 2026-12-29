import glance as g
import gleam/bit_array
import gleam/list
import gleam/option.{type Option, Some}
import gleam/result
import gleam/string
import tazuna/internal/dsl_source
import tazuna/internal/ir.{At}
import tazuna/internal/kind.{type Restricted}
import tazuna/internal/names.{type Imports}

pub type Source {
  Source(module: String, path: String, text: String)
}

pub type FindingKind {
  Refused(Restricted, at: ir.At)
  ConverterBug(at: Option(ir.At))
}

pub type Finding {
  Finding(kind: FindingKind, file: String, message: String)
}

pub fn place(f: Finding) -> Option(ir.At) {
  case f.kind {
    Refused(_, at) -> Some(at)
    ConverterBug(at) -> at
  }
}

pub type ModuleInfo {
  ModuleInfo(
    name: String,
    path: String,
    ast: g.Module,
    imports: Imports,
    lines: Lines,
  )
}

/// A module's text, with the byte offset each line starts at, to turn a byte
/// offset into a line and a column.
pub opaque type Lines {
  Lines(bits: BitArray, starts: List(Int))
}

const unread_syntax =
  "syntax the converter's Gleam parser does not read; write it another way: "

fn load(s: Source) -> Result(ModuleInfo, Finding) {
  let lines =
    Lines(
      bit_array.from_string(s.text),
      string.split(s.text, "\n")
        |> list.scan(0, fn(acc, line) {
          acc + bit_array.byte_size(bit_array.from_string(line)) + 1
        })
        |> list.prepend(0),
    )
  case g.module(s.text) {
    Ok(ast) -> {
      let ast = on_erlang(ast)
      Ok(ModuleInfo(
        s.module,
        s.path,
        ast,
        names.imports(s.module, ast.imports),
        lines,
      ))
    }
    Error(g.UnexpectedEndOfInput) ->
      Error(Finding(
        Refused(
          kind.UnreadSyntax,
          position(lines, bit_array.byte_size(lines.bits)),
        ),
        s.path,
        unread_syntax <> "the input ends before glance expects it to",
      ))
    Error(g.UnexpectedToken(_, p)) ->
      Error(Finding(
        Refused(kind.UnreadSyntax, position(lines, p.byte_offset)),
        s.path,
        unread_syntax <> "glance does not expect this token here",
      ))
  }
}

/// The module as Gleam builds it for Erlang, whose meaning a spec has: without
/// each definition that `@target` gives to another target, which may define a
/// name that the module defines for Erlang too.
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

/// The root module, the modules it imports transitively that `read` finds,
/// and the tazuna libraries any of them import.
pub fn spec_modules(
  read: fn(String) -> Result(Source, Nil),
  root: String,
) -> Result(List(ModuleInfo), Finding) {
  gather(read, [root], [])
}

/// The DSL modules: where the built-ins are declared, not converted.
pub fn dsl_modules() -> Result(List(ModuleInfo), Finding) {
  list.try_map(dsl_source.modules, fn(m) { load(Source(m.0, m.1, m.2)) })
}

fn gather(
  read: fn(String) -> Result(Source, Nil),
  queue: List(String),
  done: List(ModuleInfo),
) -> Result(List(ModuleInfo), Finding) {
  let next = fn(source: Source, rest) {
    use m <- result.try(load(source))
    let imports = list.map(m.ast.imports, fn(i) { i.definition.module })
    gather(read, list.append(rest, imports), [m, ..done])
  }
  case queue {
    [] -> {
      let imported =
        list.flat_map(done, fn(m) {
          list.map(m.ast.imports, fn(i) { i.definition.module })
        })
      let library =
        list.find(dsl_source.libraries, fn(l) {
          list.contains(imported, l.0)
          && !list.any(done, fn(m) { m.name == l.0 })
        })
      case library {
        Error(Nil) -> Ok(list.reverse(done))
        Ok(#(module, path, text)) -> next(Source(module, path, text), [])
      }
    }
    [module, ..rest] -> {
      let known =
        list.any(done, fn(m) { m.name == module })
        || list.any(dsl_source.modules, fn(d) { d.0 == module })
        || list.any(dsl_source.libraries, fn(l) { l.0 == module })
      case known, read(module) {
        False, Ok(source) -> next(source, rest)
        _, _ -> gather(read, rest, done)
      }
    }
  }
}

pub fn at(m: ModuleInfo, span: g.Span) -> ir.At {
  position(m.lines, span.start)
}

fn position(lines: Lines, offset: Int) -> ir.At {
  let #(line, start) =
    list.fold(lines.starts, #(0, 0), fn(acc, s) {
      case s <= offset {
        True -> #(acc.0 + 1, s)
        False -> acc
      }
    })
  let col =
    bit_array.slice(lines.bits, start, offset - start)
    |> result.try(bit_array.to_string)
    |> result.map(fn(s) { list.length(string.to_utf_codepoints(s)) })
    |> result.unwrap(0)
  At(line, col + 1)
}

pub fn finding(
  m: ModuleInfo,
  k: Restricted,
  span: g.Span,
  message: String,
) -> Finding {
  Finding(Refused(k, at(m, span)), m.path, message)
}

/// `gleam build` accepted the spec before the converter read it, so a name the
/// converter cannot resolve is a converter bug.
pub fn disagrees(m: ModuleInfo, span: g.Span) -> Finding {
  Finding(
    ConverterBug(Some(at(m, span))),
    m.path,
    "the converter cannot resolve a name gleam build accepted",
  )
}

pub fn partition(results: List(Result(a, e))) -> #(List(a), List(e)) {
  #(
    result.values(results),
    list.filter_map(results, fn(r) {
      case r {
        Error(e) -> Ok(e)
        Ok(_) -> Error(Nil)
      }
    }),
  )
}

pub fn bail(
  findings: List(Finding),
  next: fn() -> Result(a, List(Finding)),
) -> Result(a, List(Finding)) {
  case findings {
    [] -> next()
    _ -> Error(findings)
  }
}
