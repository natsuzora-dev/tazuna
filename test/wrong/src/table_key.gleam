import base.{type Always, type Data}
import tazuna.{type Id}
import tazuna/table.{type Table}

pub fn spec() -> tazuna.Spec {
  base.ruled(holds())
}

fn holds() -> Always {
  tazuna.rule(fn(_data: Data, _own) {
    let groups: Table(List(Id), Int) = table.new()
    table.size(groups) == 0
  })
}
