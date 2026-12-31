import tazuna.{type Id}
import tazuna/table.{type Table}

pub fn has_role(owners: Table(Id, #(Id, role)), id: Id, role: role) -> Bool {
  table.any(owners, fn(_, owner) { owner.0 == id && owner.1 == role })
}

pub fn require(
  that: Bool,
  or error: e,
  then next: fn(Nil) -> Result(a, e),
) -> Result(a, e) {
  case that {
    True -> next(Nil)
    False -> Error(error)
  }
}

pub fn sizes_fit(
  holds: fn(data) -> Bool,
) -> tazuna.Rule(fn(data, own) -> Bool) {
  tazuna.rule(fn(data, _) { holds(data) })
}
