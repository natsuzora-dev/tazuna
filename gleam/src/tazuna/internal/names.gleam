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

/// A module's imports: each alias and the module it names. A spec imports no
/// name unqualified, so a module's name for another's is `alias.name` alone.
pub type Imports {
  Imports(module: String, aliases: List(#(String, String)))
}

pub fn imports(module: String, defs: List(g.Definition(g.Import))) -> Imports {
  Imports(
    module:,
    aliases: list.filter_map(defs, fn(d) {
      let imp = d.definition
      case imp.alias {
        Some(g.Named(a)) -> Ok(#(a, imp.module))
        Some(g.Discarded(_)) -> Error(Nil)
        None -> Ok(#(last_segment(imp.module), imp.module))
      }
    }),
  )
}

pub fn last_segment(module: String) -> String {
  string.split(module, "/") |> list.last |> result.unwrap(module)
}

/// The name as the importing module writes it.
pub fn spell(imports: Imports, target: Global) -> Result(String, Nil) {
  case target {
    Prelude(name) -> Ok(name)
    InModule(module, name) if module == imports.module -> Ok(name)
    InModule(module, name) ->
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
