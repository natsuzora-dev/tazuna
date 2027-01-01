import tazuna

pub type Data {
  Data(names: List(String))
}

pub type Event {
  Named(name: String)
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [names()], externals: [])
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: 1, except: [], values: [])
}

fn names() -> tazuna.Service {
  tazuna.service(
    "names",
    start: Data(names: ["Ada", "Alan"]),
    apply: fn(data: Data, event: Event) { Data([event.name, ..data.names]) },
    inputs: [],
    outputs: [],
    always: [],
    deadlines: [],
    own_deadlines: [],
  )
}
