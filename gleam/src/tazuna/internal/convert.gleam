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
  External, Recursion, RecursiveType, RootSpec, ShadowedImport,
}
import tazuna/internal/names.{type Imports, InModule}
import tazuna/internal/print
import tazuna/internal/spec_source.{
  type Finding, type ModuleInfo, type Source, Finding, bail, finding,
}
import tazuna/internal/typing

pub fn ir_text(p: ir.Program(ir.Ty)) -> String {
  json.canonical(ir.to_json(p))
}

pub fn convert(
  read: fn(String) -> Result(Source, Nil),
  root_module: String,
) -> Result(ir.Program(ir.Ty), List(Finding)) {
  program(read, root_module)
  |> result.map_error(list.sort(_, by_place))
}

fn program(
  read: fn(String) -> Result(Source, Nil),
  root_module: String,
) -> Result(ir.Program(ir.Ty), List(Finding)) {
  use mods <- result.try(
    spec_source.spec_modules(read, root_module) |> result.map_error(list.wrap),
  )
  use dsls <- result.try(
    spec_source.dsl_modules() |> result.map_error(list.wrap),
  )
  use <- bail(list.flat_map(mods, module_findings))
  use declared <- result.try(typing.declare(dsls, mods))
  use <- bail(first_type_cycle(declared, mods))
  use program <- result.try(typing.program(
    declared,
    InModule(root_module, "spec"),
  ))
  use <- bail(first_reference_cycle(program))
  use <- bail(list.filter_map(mods, round_trip(program, _)))
  use <- bail(root_findings(program, declared, root_module))
  Ok(program)
}

fn root_findings(
  p: ir.Program(ir.Ty),
  declared: typing.Declarations,
  root_module: String,
) -> List(Finding) {
  let path = list.key_find(p.sources, root_module) |> result.unwrap(root_module)
  case list.find(p.functions, fn(f) { f.name == p.root }) {
    Error(Nil) -> [
      Finding(
        kind.Restricted(RootSpec),
        path,
        None,
        "the root module defines no spec() -> tazuna.Spec",
      ),
    ]
    Ok(f) ->
      case f.params, typing.unalias(declared, f.ret) {
        [], ir.Con(InModule("tazuna", "Spec"), []) -> []
        _, _ -> [
          Finding(
            kind.Restricted(RootSpec),
            path,
            Some(f.at),
            "spec must be spec() -> tazuna.Spec, the function the engine evaluates",
          ),
        ]
      }
  }
}

fn by_place(a: Finding, b: Finding) -> order.Order {
  use <- order.lazy_break_tie(string.compare(a.file, b.file))
  case a.at, b.at {
    Some(x), Some(y) ->
      order.break_tie(int.compare(x.line, y.line), int.compare(x.col, y.col))
    Some(_), None -> order.Lt
    None, Some(_) -> order.Gt
    None, None -> order.Eq
  }
}

fn round_trip(p: ir.Program(ir.Ty), m: ModuleInfo) -> Result(Finding, Nil) {
  case round_trip_module(p, m.name, m.imports, m.ast) {
    Ok(Nil) -> Error(Nil)
    Error(message) ->
      Ok(Finding(kind.Internal(kind.Convert), m.path, None, message))
  }
}

pub fn round_trip_module(
  p: ir.Program(ir.Ty),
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
  let own_values =
    list.flatten([
      list.map(m.ast.functions, fn(d) {
        #(d.definition.name, d.definition.location)
      }),
      list.map(m.ast.constants, fn(d) {
        #(d.definition.name, d.definition.location)
      }),
      list.flat_map(m.ast.custom_types, fn(d) {
        list.map(d.definition.variants, fn(v) {
          #(v.name, d.definition.location)
        })
      }),
    ])
  // Gleam accepts a local value that shadows an unqualified import, with a
  // warning; a spec gives each name one meaning.
  let shadowed =
    list.filter_map(own_values, fn(o) {
      case list.key_find(m.imports.values, o.0) {
        Ok(InModule(module, _)) ->
          Ok(finding(
            m,
            ShadowedImport,
            o.1,
            o.0
              <> " is defined here and imported from "
              <> module
              <> "; rename one so each name means one thing",
          ))
        _ -> Error(Nil)
      }
    })
  list.append(externals, shadowed)
}

fn first_reference_cycle(p: ir.Program(t)) -> List(Finding) {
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
      kind.Restricted(Recursion),
      file,
      Some(at),
      "recursion: "
        <> string.join(list.map(path, names.text), " -> ")
        <> "; Lean evaluates and encodes spec functions by unfolding, so references must not form a cycle",
    )
  })
  |> result.map(list.wrap)
  |> result.unwrap([])
}

fn first_type_cycle(
  declared: typing.Declarations,
  mods: List(ModuleInfo),
) -> List(Finding) {
  let graph = typing.type_graph(declared)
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
