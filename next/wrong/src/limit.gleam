import base.{type Data}
import tazuna.{type Id, OutsideIds}
import tazuna/table.{type Table}

/// Alike and not the same as the data of the service.
pub type Alike {
  Data(counts: Table(Id, Int))
}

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

pub fn of_alike_data() -> tazuna.Model {
  tazuna.model(
    at_most: 2,
    except: [tazuna.limit(of: fn(data: Alike) { data.counts }, at_most: 3)],
    values: [],
  )
}

pub fn ids_twice() -> tazuna.Model {
  tazuna.model(at_most: 2, except: [], values: [OutsideIds(1), OutsideIds(2)])
}
