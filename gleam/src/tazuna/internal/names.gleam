import glance as g
import gleam/list
import gleam/option.{None, Some}
import gleam/result
import gleam/string

/// A module-level name: one of the prelude's, `Int` or `True`, or one a module
/// defines.
pub type Global {
  Prelude(name: String)
  InModule(module: String, name: String)
}

/// The IR's spelling: `Int`, `module.name`.
pub fn text(global: Global) -> String {
  case global {
    Prelude(name) -> name
    InModule(module, name) -> module <> "." <> name
  }
}

/// The name without its module, as its own module writes it.
pub fn bare(global: Global) -> String {
  case global {
    Prelude(name) | InModule(_, name) -> name
  }
}

pub fn in_module(global: Global, module: String) -> Bool {
  case global {
    InModule(m, _) -> m == module
    Prelude(_) -> False
  }
}

pub type Imports {
  Imports(
    module: String,
    aliases: List(#(String, String)),
    values: List(#(String, Global)),
    types: List(#(String, Global)),
  )
}

pub fn imports(module: String, defs: List(g.Definition(g.Import))) -> Imports {
  list.fold(defs, Imports(module, [], [], []), fn(acc, d) {
    let imp = d.definition
    let alias = case imp.alias {
      Some(g.Named(a)) -> [#(a, imp.module)]
      Some(g.Discarded(_)) -> []
      None -> [#(last_segment(imp.module), imp.module)]
    }
    let unqualified = fn(us: List(g.UnqualifiedImport)) {
      list.map(us, fn(u) {
        #(option.unwrap(u.alias, u.name), InModule(imp.module, u.name))
      })
    }
    Imports(
      module:,
      aliases: list.append(acc.aliases, alias),
      values: list.append(acc.values, unqualified(imp.unqualified_values)),
      types: list.append(acc.types, unqualified(imp.unqualified_types)),
    )
  })
}

fn last_segment(module: String) -> String {
  string.split(module, "/") |> list.last |> result.unwrap(module)
}

pub fn spell_value(imports: Imports, target: Global) -> Result(String, Nil) {
  spell(imports, imports.values, target)
}

pub fn spell_type(imports: Imports, target: Global) -> Result(String, Nil) {
  spell(imports, imports.types, target)
}

fn spell(
  imports: Imports,
  unqualified: List(#(String, Global)),
  target: Global,
) -> Result(String, Nil) {
  case target, list.find(unqualified, fn(u) { u.1 == target }) {
    InModule(module, name), _ if module == imports.module -> Ok(name)
    _, Ok(#(local, _)) -> Ok(local)
    Prelude(name), Error(_) -> Ok(name)
    InModule(module, name), Error(_) ->
      list.find(imports.aliases, fn(a) { a.1 == module })
      |> result.map(fn(a) { a.0 <> "." <> name })
  }
}

pub fn constructor(type_: Global, variant: String) -> Global {
  case type_ {
    Prelude(_) -> Prelude(variant)
    InModule(module, _) -> InModule(module, variant)
  }
}
