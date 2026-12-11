import glance as g
import gleam/dict.{type Dict}
import gleam/int
import gleam/list
import gleam/option.{None, Some}
import gleam/order
import gleam/result
import gleam/string
import tazuna/internal/ir
import tazuna/internal/json
import tazuna/internal/kind.{
  External, Recursion, RecursiveType, UnqualifiedImport,
}
import tazuna/internal/lower
import tazuna/internal/names.{type Imports, InModule}
import tazuna/internal/print
import tazuna/internal/spec_source.{
  type Finding, type ModuleInfo, type Source, ConverterBug, Finding, Refused,
  bail, finding,
}

pub fn ir_text(p: ir.Program, version: String) -> String {
  json.canonical(ir.to_json(p, version))
}

/// Why the converter wrote no IR: lines about the spec's code, or a root
/// module without the function the engine evaluates, which is the command
/// line's error, as a `--model` naming no model is.
pub type Refusal {
  Findings(List(Finding))
  NoRootSpec(message: String)
}

pub fn convert(
  read: fn(String) -> Result(Source, Nil),
  root_module: String,
) -> Result(ir.Program, Refusal) {
  case program(read, root_module) {
    Ok(p) -> root_spec(p.0, p.1, root_module)
    Error(findings) -> Error(Findings(list.sort(findings, by_place)))
  }
}

fn program(
  read: fn(String) -> Result(Source, Nil),
  root_module: String,
) -> Result(#(ir.Program, lower.Declarations), List(Finding)) {
  use mods <- result.try(
    spec_source.spec_modules(read, root_module) |> result.map_error(list.wrap),
  )
  use dsls <- result.try(
    spec_source.dsl_modules() |> result.map_error(list.wrap),
  )
  use <- bail(list.flat_map(mods, module_findings))
  use declared <- result.try(lower.declare(dsls, mods))
  use <- bail(first_type_cycle(declared, mods))
  use program <- result.try(lower.program(
    declared,
    InModule(root_module, "spec"),
  ))
  use <- bail(first_reference_cycle(program))
  use <- bail(list.filter_map(mods, round_trip(program, _)))
  Ok(#(program, declared))
}

fn root_spec(
  p: ir.Program,
  declared: lower.Declarations,
  root_module: String,
) -> Result(ir.Program, Refusal) {
  case list.find(p.functions, fn(f) { f.name == p.root }) {
    Error(Nil) ->
      Error(NoRootSpec(
        root_module
        <> " defines no spec() -> tazuna.Spec, the function the engine evaluates",
      ))
    Ok(f) ->
      case f.params, lower.unalias(declared, f.ret) {
        [], ir.Con(InModule("tazuna", "Spec"), []) -> Ok(p)
        _, _ ->
          Error(NoRootSpec(
            root_module
            <> " defines spec with another type; the engine evaluates spec() -> tazuna.Spec",
          ))
      }
  }
}

fn by_place(a: Finding, b: Finding) -> order.Order {
  use <- order.lazy_break_tie(string.compare(a.file, b.file))
  case spec_source.place(a), spec_source.place(b) {
    Some(x), Some(y) ->
      order.break_tie(int.compare(x.line, y.line), int.compare(x.col, y.col))
    Some(_), None -> order.Lt
    None, Some(_) -> order.Gt
    None, None -> order.Eq
  }
}

fn round_trip(p: ir.Program, m: ModuleInfo) -> Result(Finding, Nil) {
  case round_trip_module(p, m.name, m.imports, m.ast) {
    Ok(Nil) -> Error(Nil)
    Error(message) -> Ok(Finding(ConverterBug(None), m.path, message))
  }
}

pub fn round_trip_module(
  p: ir.Program,
  name: String,
  imports: Imports,
  ast: g.Module,
) -> Result(Nil, String) {
  let mine = names.in_module(_, name)
  print.round_trip(
    imports,
    ast,
    list.filter(p.types, fn(t) { mine(t.name) }),
    list.filter(p.aliases, fn(a) { mine(a.name) }),
    list.filter(p.constants, fn(c) { mine(c.name) }),
    list.filter(p.functions, fn(f) { mine(f.name) }),
  )
}

fn module_findings(m: ModuleInfo) -> List(Finding) {
  let externals =
    list.filter_map(m.ast.functions, fn(d) {
      case list.any(d.attributes, fn(a) { a.name == "external" }) {
        True ->
          Ok(finding(
            m,
            External,
            d.definition.location,
            "@external function "
              <> d.definition.name
              <> ": Lean cannot see its body",
          ))
        False -> Error(Nil)
      }
    })
  // A spec refers to another module's name only qualified, so each name has
  // one spelling and no local name can shadow an imported one.
  let unqualified =
    list.filter_map(m.ast.imports, fn(d) {
      let imp = d.definition
      let alias = case imp.alias {
        Some(g.Named(alias)) -> alias
        _ -> names.last_segment(imp.module)
      }
      let named =
        list.append(
          list.map(imp.unqualified_types, fn(t) { #("type " <> t.name, t.name) }),
          list.map(imp.unqualified_values, fn(v) { #(v.name, v.name) }),
        )
      case named {
        [] -> Error(Nil)
        [first, ..] ->
          Ok(finding(
            m,
            UnqualifiedImport,
            imp.location,
            "import "
              <> imp.module
              <> " names "
              <> string.join(list.map(named, fn(n) { n.0 }), ", ")
              <> " unqualified; drop the braces and write each name qualified, as "
              <> alias
              <> "."
              <> first.1,
          ))
      }
    })
  list.append(externals, unqualified)
}

fn first_reference_cycle(p: ir.Program) -> List(Finding) {
  let definitions =
    list.flat_map(p.sources, fn(source) {
      let #(module, file) = source
      let mine = names.in_module(_, module)
      list.append(
        list.filter_map(p.functions, fn(f) {
          case mine(f.name) {
            True -> Ok(#(f.name, file, ir.references(f.body)))
            False -> Error(Nil)
          }
        }),
        list.filter_map(p.constants, fn(c) {
          case mine(c.name) {
            True -> Ok(#(c.name, file, ir.references(c.value)))
            False -> Error(Nil)
          }
        }),
      )
    })
  let graph =
    dict.from_list(
      list.map(definitions, fn(d) { #(d.0, list.map(d.2, fn(r) { r.0 })) }),
    )
  list.find_map(definitions, fn(d) {
    let #(name, file, refs) = d
    use path <- result.try(cycle(graph, name, [], name))
    use #(_, at) <- result.map(case path {
      [_, next, ..] -> list.find(refs, fn(r) { r.0 == next })
      _ -> Error(Nil)
    })
    Finding(
      Refused(Recursion, at),
      file,
      "recursion: "
        <> string.join(list.map(path, names.text), " -> ")
        <> "; Lean evaluates and encodes spec functions by unfolding, so references must not form a cycle",
    )
  })
  |> result.map(list.wrap)
  |> result.unwrap([])
}

fn first_type_cycle(
  declared: lower.Declarations,
  mods: List(ModuleInfo),
) -> List(Finding) {
  let graph = lower.type_graph(declared)
  let declarations =
    list.flat_map(mods, fn(m) {
      list.map(list.reverse(m.ast.custom_types), fn(d) {
        #(m, d.definition.name, d.definition.location)
      })
    })
  list.find_map(declarations, fn(d) {
    let #(m, name, span) = d
    let global = InModule(m.name, name)
    use path <- result.map(cycle(graph, global, [], global))
    finding(
      m,
      RecursiveType,
      span,
      "recursive type: "
        <> string.join(list.map(path, names.text), " -> ")
        <> "; a spec walks values without recursion, so keep the nested values in a table keyed by an id",
    )
  })
  |> result.map(list.wrap)
  |> result.unwrap([])
}

fn cycle(
  graph: Dict(a, List(a)),
  start: a,
  path: List(a),
  node: a,
) -> Result(List(a), Nil) {
  case dict.get(graph, node) {
    Error(_) -> Error(Nil)
    Ok(out) ->
      list.find_map(out, fn(next) {
        case next == start, list.contains([node, ..path], next) {
          True, _ -> Ok(list.reverse([next, node, ..path]))
          False, True -> Error(Nil)
          False, False -> cycle(graph, start, [node, ..path], next)
        }
      })
  }
}
