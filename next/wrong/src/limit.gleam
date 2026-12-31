import base.{type Data}
import tazuna
import tazuna/table

pub type Other {
  Other(names: List(String))
}

pub fn spec() -> tazuna.Spec {
  base.alone(base.counts([], [], []))
}

pub fn no_field() -> tazuna.Model {
  tazuna.model(
    at_most: 2,
    except: [
      tazuna.limit(of: fn(data: Data) { table.values(data.counts) }, at_most: 3),
    ],
    values: [],
  )
}

pub fn of_no_service() -> tazuna.Model {
  tazuna.model(
    at_most: 2,
    except: [tazuna.limit(of: fn(data: Other) { data.names }, at_most: 3)],
    values: [],
  )
}

pub fn twice() -> tazuna.Model {
  tazuna.model(
    at_most: 2,
    except: [
      tazuna.limit(of: fn(data: Data) { data.counts }, at_most: 3),
      tazuna.limit(of: fn(data: Data) { data.counts }, at_most: 4),
    ],
    values: [],
  )
}
