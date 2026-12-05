import glance as g
import gleam/list
import gleam/option.{None, Some}
import gleam/result
import gleam/string

/// A module-level name, which the IR spells `module.name`. A prelude type has
/// no module, `Int`, while a prelude value is in the module `gleam`,
/// `gleam.True`.
pub type Global {
  Global(module: String, name: String)
}

const prelude_type_module = ""

const prelude_value_module = "gleam"

pub fn global(module: String, name: String) -> String {
  case module {
    "" -> name
    _ -> module <> "." <> name
  }
}

pub fn prelude_value(name: String) -> String {
  global(prelude_value_module, name)
}

pub fn parse(text: String) -> Global {
  case string.split(text, ".") |> list.reverse {
    [name, ..rest] if rest != [] ->
      Global(string.join(list.reverse(rest), "."), name)
    _ -> Global(prelude_type_module, text)
  }
}

pub type Imports {
  Imports(
    module: String,
    aliases: List(#(String, String)),
    values: List(#(String, String)),
    types: List(#(String, String)),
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
        #(option.unwrap(u.alias, u.name), global(imp.module, u.name))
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

pub fn spell_value(imports: Imports, target: String) -> Result(String, Nil) {
  spell(imports, imports.values, prelude_value_module, target)
}

pub fn spell_type(imports: Imports, target: String) -> Result(String, Nil) {
  spell(imports, imports.types, prelude_type_module, target)
}

fn spell(
  imports: Imports,
  unqualified: List(#(String, String)),
  prelude: String,
  target: String,
) -> Result(String, Nil) {
  let Global(module, name) = parse(target)
  case list.find(unqualified, fn(u) { u.1 == target }) {
    _ if module == imports.module -> Ok(name)
    Ok(#(local, _)) -> Ok(local)
    Error(_) if module == prelude -> Ok(name)
    Error(_) ->
      list.find(imports.aliases, fn(a) { a.1 == module })
      |> result.map(fn(a) { a.0 <> "." <> name })
  }
}

pub fn constructor(type_: String, variant: String) -> String {
  case parse(type_).module {
    module if module == prelude_type_module -> prelude_value(variant)
    module -> global(module, variant)
  }
}
