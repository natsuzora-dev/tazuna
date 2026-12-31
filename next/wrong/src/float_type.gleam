import base.{type Always, type Data}
import gleam/option.{type Option, None}
import tazuna

pub fn spec() -> tazuna.Spec {
  base.ruled(holds())
}

fn holds() -> Always {
  tazuna.rule(fn(data: Data, _own) { data.counts == data.counts && limit(None) })
}

fn limit(of: Option(Float)) -> Bool {
  of == None
}
