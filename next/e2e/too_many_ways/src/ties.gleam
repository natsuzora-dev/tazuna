//// One command ties forty new things in two rings, and nothing says which is which. The trace has one ring.

import tazuna.{type Ask, type Id, type Input, type Step}

pub type Event {
  Tied(one: Id, to: Id)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      tazuna.service(
        "ties",
        start: Nil,
        apply: fn(_data: Nil, _event: Event) { Nil },
        inputs: [tie()],
        outputs: [],
        always: [],
        deadlines: [],
        own_deadlines: [],
      ),
    ],
    externals: [],
  )
}

fn tie() -> Input(Nil, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Nil)) { True },
    requires: [],
    events: fn(_data, _ask, step: Step) -> Result(List(Event), Nil) {
      Ok([
        Tied(tazuna.new_id(step, "n0"), to: tazuna.new_id(step, "n1")),
        Tied(tazuna.new_id(step, "n1"), to: tazuna.new_id(step, "n2")),
        Tied(tazuna.new_id(step, "n2"), to: tazuna.new_id(step, "n3")),
        Tied(tazuna.new_id(step, "n3"), to: tazuna.new_id(step, "n4")),
        Tied(tazuna.new_id(step, "n4"), to: tazuna.new_id(step, "n5")),
        Tied(tazuna.new_id(step, "n5"), to: tazuna.new_id(step, "n6")),
        Tied(tazuna.new_id(step, "n6"), to: tazuna.new_id(step, "n7")),
        Tied(tazuna.new_id(step, "n7"), to: tazuna.new_id(step, "n8")),
        Tied(tazuna.new_id(step, "n8"), to: tazuna.new_id(step, "n9")),
        Tied(tazuna.new_id(step, "n9"), to: tazuna.new_id(step, "n10")),
        Tied(tazuna.new_id(step, "n10"), to: tazuna.new_id(step, "n11")),
        Tied(tazuna.new_id(step, "n11"), to: tazuna.new_id(step, "n12")),
        Tied(tazuna.new_id(step, "n12"), to: tazuna.new_id(step, "n13")),
        Tied(tazuna.new_id(step, "n13"), to: tazuna.new_id(step, "n14")),
        Tied(tazuna.new_id(step, "n14"), to: tazuna.new_id(step, "n15")),
        Tied(tazuna.new_id(step, "n15"), to: tazuna.new_id(step, "n16")),
        Tied(tazuna.new_id(step, "n16"), to: tazuna.new_id(step, "n17")),
        Tied(tazuna.new_id(step, "n17"), to: tazuna.new_id(step, "n18")),
        Tied(tazuna.new_id(step, "n18"), to: tazuna.new_id(step, "n19")),
        Tied(tazuna.new_id(step, "n19"), to: tazuna.new_id(step, "n0")),
        Tied(tazuna.new_id(step, "n20"), to: tazuna.new_id(step, "n21")),
        Tied(tazuna.new_id(step, "n21"), to: tazuna.new_id(step, "n22")),
        Tied(tazuna.new_id(step, "n22"), to: tazuna.new_id(step, "n23")),
        Tied(tazuna.new_id(step, "n23"), to: tazuna.new_id(step, "n24")),
        Tied(tazuna.new_id(step, "n24"), to: tazuna.new_id(step, "n25")),
        Tied(tazuna.new_id(step, "n25"), to: tazuna.new_id(step, "n26")),
        Tied(tazuna.new_id(step, "n26"), to: tazuna.new_id(step, "n27")),
        Tied(tazuna.new_id(step, "n27"), to: tazuna.new_id(step, "n28")),
        Tied(tazuna.new_id(step, "n28"), to: tazuna.new_id(step, "n29")),
        Tied(tazuna.new_id(step, "n29"), to: tazuna.new_id(step, "n30")),
        Tied(tazuna.new_id(step, "n30"), to: tazuna.new_id(step, "n31")),
        Tied(tazuna.new_id(step, "n31"), to: tazuna.new_id(step, "n32")),
        Tied(tazuna.new_id(step, "n32"), to: tazuna.new_id(step, "n33")),
        Tied(tazuna.new_id(step, "n33"), to: tazuna.new_id(step, "n34")),
        Tied(tazuna.new_id(step, "n34"), to: tazuna.new_id(step, "n35")),
        Tied(tazuna.new_id(step, "n35"), to: tazuna.new_id(step, "n36")),
        Tied(tazuna.new_id(step, "n36"), to: tazuna.new_id(step, "n37")),
        Tied(tazuna.new_id(step, "n37"), to: tazuna.new_id(step, "n38")),
        Tied(tazuna.new_id(step, "n38"), to: tazuna.new_id(step, "n39")),
        Tied(tazuna.new_id(step, "n39"), to: tazuna.new_id(step, "n20")),
      ])
    },
    ensures: [],
  )
}
