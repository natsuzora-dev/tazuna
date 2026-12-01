import gleam/option.{None, Some}
import tazuna.{type ApplyContext, type TimerContext}
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Caller {
  User
}

pub type Phase {
  Idle
  Waiting
  Pinging
}

pub type R1 {
  R1(items: Table(Int, Instant), total: Int)
}

pub type E1 {
  Put1(key: Int, value: Instant)
  Del1(key: Int)
  Bumped1(amount: Int)
  Ping1
}

pub type R2 {
  R2(items: Table(Int, Instant), total: Int)
}

pub type E2 {
  Put2(key: Int, value: Instant)
  Del2(key: Int)
  Bumped2(amount: Int)
  Ping2
}

pub type R3 {
  R3(items: Table(Int, Instant), total: Int)
}

pub type E3 {
  Put3(key: Int, value: Instant)
  Del3(key: Int)
  Bumped3(amount: Int)
  Ping3
}

pub type R4 {
  R4(items: Table(Int, Instant), total: Int)
}

pub type E4 {
  Put4(key: Int, value: Instant)
  Del4(key: Int)
  Bumped4(amount: Int)
  Ping4
}

pub type R5 {
  R5(items: Table(Int, Instant), total: Int)
}

pub type E5 {
  Put5(key: Int, value: Instant)
  Del5(key: Int)
  Bumped5(amount: Int)
  Ping5
}

pub type R6 {
  R6(items: Table(Int, Instant), total: Int)
}

pub type E6 {
  Put6(key: Int, value: Instant)
  Del6(key: Int)
  Bumped6(amount: Int)
  Ping6
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      tazuna.erase_service(s1()),
      tazuna.erase_service(s2()),
      tazuna.erase_service(s3()),
      tazuna.erase_service(s4()),
      tazuna.erase_service(s5()),
      tazuna.erase_service(s6()),
    ],
    externals: [mail()],
  )
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, budgets: [], scopes: [
    scope1(),
    scope2(),
    scope3(),
    scope4(),
    scope5(),
    scope6(),
  ])
}

fn s1() -> tazuna.Service(R1) {
  tazuna.service(
    name: "s1",
    init: R1(items: table.new(), total: 0),
    apply: apply1,
    subscribes: [tazuna.subscribe(to: tick(), wrap: Bumped1)],
    declares: [
      tazuna.declare_command(put1()),
      tazuna.declare_command(del1()),
      tazuna.declare_command(bump1()),
    ],
    machines: [tazuna.erase_machine(watch1())],
    reactions: [again1()],
    invariants: invariants1,
    responses: [a_put_is_pinged1(), a_positive_put_is_bumped1()],
    cascade: 2,
    scenarios: [],
  )
}

fn apply1(ctx: ApplyContext(R1), event: E1) -> R1 {
  let records = ctx.records
  case event {
    Put1(key, value) ->
      R1(items: table.insert(records.items, key, value), total: records.total)
    Del1(key) ->
      R1(items: table.remove(records.items, key), total: records.total)
    Bumped1(amount) -> R1(items: records.items, total: records.total + amount)
    Ping1 -> records
  }
}

fn put1() -> tazuna.Command(R1, E1, Caller, Int, Nil) {
  tazuna.command(
    name: "put1",
    callers: [tazuna.Outside(User)],
    accepts: fn(key) { [#("small key", key < 10)] },
    decide: fn(ctx) {
      Ok([Put1(ctx.input, instant.add(ctx.now, duration.milliseconds(10)))])
    },
    ensures: fn(ctx, after: R1) {
      [
        #(
          "kept",
          table.get(after.items, ctx.input)
            == Some(instant.add(ctx.now, duration.milliseconds(10))),
        ),
      ]
    },
  )
}

fn del1() -> tazuna.Command(R1, E1, Caller, Int, Nil) {
  tazuna.command(
    name: "del1",
    callers: [tazuna.Outside(User)],
    accepts: fn(_key) { [] },
    decide: fn(ctx) { Ok([Del1(ctx.input)]) },
    ensures: fn(_ctx, _after) { [] },
  )
}

fn bump1() -> tazuna.Command(R1, E1, Caller, Int, Nil) {
  tazuna.command(
    name: "bump1",
    callers: [tazuna.Outside(User), tazuna.Own],
    accepts: fn(amount) { [#("positive", amount > 0)] },
    decide: fn(ctx) { Ok([Bumped1(ctx.input)]) },
    ensures: fn(ctx, after: R1) {
      [#("grows", after.total > ctx.records.total)]
    },
  )
}

fn watch1() -> tazuna.Machine(R1, E1, Int, Phase) {
  tazuna.machine(
    name: "watch1",
    instances: fn(records: R1) { table.keys(records.items) },
    initial: Idle,
    on: fn(ctx, event) {
      case ctx.state, event {
        Idle, Put1(key, _) if key == ctx.key -> tazuna.Enter(Waiting)
        _, _ -> tazuna.Stay
      }
    },
    timer: tazuna.timer(
      due: fn(ctx: TimerContext(R1, Int, Phase)) {
        case ctx.state, table.get(ctx.records.items, ctx.key) {
          Waiting, Some(at) -> Some(tazuna.Timer(at: at, enter: Pinging))
          _, _ -> None
        }
      },
      firing: tazuna.late_by_at_most(duration.milliseconds(0)),
    ),
    effect: fn(ctx) {
      case ctx.state {
        Pinging ->
          Some(
            tazuna.request_command(
              command: send(),
              input: ctx.key,
              on_answer: fn(answer) {
                case answer {
                  Ok(Nil) -> [Ping1]
                  Error(_) -> []
                }
              },
            ),
          )
        _ -> None
      }
    },
    invariants: fn(ctx) { [#("key is small", ctx.key < 10)] },
  )
}

fn again1() -> tazuna.Reaction(R1, E1) {
  tazuna.reaction(name: "again1", react: fn(_ctx, event) {
    case event {
      Put1(key, _) -> [
        tazuna.send_command(
          command: bump1(),
          input: key,
          on_answer: fn(_answer) { [] },
        ),
      ]
      _ -> []
    }
  })
}

fn invariants1(records: R1) -> tazuna.Rules {
  [
    #("total not negative", records.total >= 0),
    #("few items", table.size(records.items) <= 2),
  ]
}

fn a_put_is_pinged1() -> tazuna.Response(R1, E1) {
  tazuna.response(
    name: "a put is pinged",
    after: fn(event) {
      case event {
        Put1(_, _) -> True
        _ -> False
      }
    },
    then: fn(_trigger, event) {
      case event {
        Ping1 -> True
        _ -> False
      }
    },
    within: duration.milliseconds(20),
    deadline: fn(records: R1, trigger) {
      case trigger {
        Put1(key, _) -> table.get(records.items, key)
        _ -> None
      }
    },
  )
}

fn a_positive_put_is_bumped1() -> tazuna.Response(R1, E1) {
  tazuna.response(
    name: "a positive put is bumped",
    after: fn(event) {
      case event {
        Put1(key, _) -> key > 0
        _ -> False
      }
    },
    then: fn(_trigger, event) {
      case event {
        Bumped1(_) -> True
        _ -> False
      }
    },
    within: duration.milliseconds(0),
    deadline: fn(_records, _trigger) { None },
  )
}

fn scope1() -> tazuna.Scope {
  tazuna.scope(
    service: s1(),
    creates: [
      tazuna.create(table: fn(records: R1) { records.items }, at_most: 2),
    ],
    others_at_most: 2,
    steps: 5,
    explore_depth: 0,
    explore_states: 1,
    waits: [],
    values: [],
  )
}

fn s2() -> tazuna.Service(R2) {
  tazuna.service(
    name: "s2",
    init: R2(items: table.new(), total: 0),
    apply: apply2,
    subscribes: [tazuna.subscribe(to: tick(), wrap: Bumped2)],
    declares: [
      tazuna.declare_command(put2()),
      tazuna.declare_command(del2()),
      tazuna.declare_command(bump2()),
    ],
    machines: [tazuna.erase_machine(watch2())],
    reactions: [again2()],
    invariants: invariants2,
    responses: [a_put_is_pinged2(), a_positive_put_is_bumped2()],
    cascade: 2,
    scenarios: [],
  )
}

fn apply2(ctx: ApplyContext(R2), event: E2) -> R2 {
  let records = ctx.records
  case event {
    Put2(key, value) ->
      R2(items: table.insert(records.items, key, value), total: records.total)
    Del2(key) ->
      R2(items: table.remove(records.items, key), total: records.total)
    Bumped2(amount) -> R2(items: records.items, total: records.total + amount)
    Ping2 -> records
  }
}

fn put2() -> tazuna.Command(R2, E2, Caller, Int, Nil) {
  tazuna.command(
    name: "put2",
    callers: [tazuna.Outside(User)],
    accepts: fn(key) { [#("small key", key < 10)] },
    decide: fn(ctx) {
      Ok([Put2(ctx.input, instant.add(ctx.now, duration.milliseconds(10)))])
    },
    ensures: fn(ctx, after: R2) {
      [
        #(
          "kept",
          table.get(after.items, ctx.input)
            == Some(instant.add(ctx.now, duration.milliseconds(10))),
        ),
      ]
    },
  )
}

fn del2() -> tazuna.Command(R2, E2, Caller, Int, Nil) {
  tazuna.command(
    name: "del2",
    callers: [tazuna.Outside(User)],
    accepts: fn(_key) { [] },
    decide: fn(ctx) { Ok([Del2(ctx.input)]) },
    ensures: fn(_ctx, _after) { [] },
  )
}

fn bump2() -> tazuna.Command(R2, E2, Caller, Int, Nil) {
  tazuna.command(
    name: "bump2",
    callers: [tazuna.Outside(User), tazuna.Own],
    accepts: fn(amount) { [#("positive", amount > 0)] },
    decide: fn(ctx) { Ok([Bumped2(ctx.input)]) },
    ensures: fn(ctx, after: R2) {
      [#("grows", after.total > ctx.records.total)]
    },
  )
}

fn watch2() -> tazuna.Machine(R2, E2, Int, Phase) {
  tazuna.machine(
    name: "watch2",
    instances: fn(records: R2) { table.keys(records.items) },
    initial: Idle,
    on: fn(ctx, event) {
      case ctx.state, event {
        Idle, Put2(key, _) if key == ctx.key -> tazuna.Enter(Waiting)
        _, _ -> tazuna.Stay
      }
    },
    timer: tazuna.timer(
      due: fn(ctx: TimerContext(R2, Int, Phase)) {
        case ctx.state, table.get(ctx.records.items, ctx.key) {
          Waiting, Some(at) -> Some(tazuna.Timer(at: at, enter: Pinging))
          _, _ -> None
        }
      },
      firing: tazuna.late_by_at_most(duration.milliseconds(0)),
    ),
    effect: fn(ctx) {
      case ctx.state {
        Pinging ->
          Some(
            tazuna.request_command(
              command: send(),
              input: ctx.key,
              on_answer: fn(answer) {
                case answer {
                  Ok(Nil) -> [Ping2]
                  Error(_) -> []
                }
              },
            ),
          )
        _ -> None
      }
    },
    invariants: fn(ctx) { [#("key is small", ctx.key < 10)] },
  )
}

fn again2() -> tazuna.Reaction(R2, E2) {
  tazuna.reaction(name: "again2", react: fn(_ctx, event) {
    case event {
      Put2(key, _) -> [
        tazuna.send_command(
          command: bump2(),
          input: key,
          on_answer: fn(_answer) { [] },
        ),
      ]
      _ -> []
    }
  })
}

fn invariants2(records: R2) -> tazuna.Rules {
  [
    #("total not negative", records.total >= 0),
    #("few items", table.size(records.items) <= 2),
  ]
}

fn a_put_is_pinged2() -> tazuna.Response(R2, E2) {
  tazuna.response(
    name: "a put is pinged",
    after: fn(event) {
      case event {
        Put2(_, _) -> True
        _ -> False
      }
    },
    then: fn(_trigger, event) {
      case event {
        Ping2 -> True
        _ -> False
      }
    },
    within: duration.milliseconds(20),
    deadline: fn(records: R2, trigger) {
      case trigger {
        Put2(key, _) -> table.get(records.items, key)
        _ -> None
      }
    },
  )
}

fn a_positive_put_is_bumped2() -> tazuna.Response(R2, E2) {
  tazuna.response(
    name: "a positive put is bumped",
    after: fn(event) {
      case event {
        Put2(key, _) -> key > 0
        _ -> False
      }
    },
    then: fn(_trigger, event) {
      case event {
        Bumped2(_) -> True
        _ -> False
      }
    },
    within: duration.milliseconds(0),
    deadline: fn(_records, _trigger) { None },
  )
}

fn scope2() -> tazuna.Scope {
  tazuna.scope(
    service: s2(),
    creates: [
      tazuna.create(table: fn(records: R2) { records.items }, at_most: 2),
    ],
    others_at_most: 2,
    steps: 5,
    explore_depth: 0,
    explore_states: 1,
    waits: [],
    values: [],
  )
}

fn s3() -> tazuna.Service(R3) {
  tazuna.service(
    name: "s3",
    init: R3(items: table.new(), total: 0),
    apply: apply3,
    subscribes: [tazuna.subscribe(to: tick(), wrap: Bumped3)],
    declares: [
      tazuna.declare_command(put3()),
      tazuna.declare_command(del3()),
      tazuna.declare_command(bump3()),
    ],
    machines: [tazuna.erase_machine(watch3())],
    reactions: [again3()],
    invariants: invariants3,
    responses: [a_put_is_pinged3(), a_positive_put_is_bumped3()],
    cascade: 2,
    scenarios: [],
  )
}

fn apply3(ctx: ApplyContext(R3), event: E3) -> R3 {
  let records = ctx.records
  case event {
    Put3(key, value) ->
      R3(items: table.insert(records.items, key, value), total: records.total)
    Del3(key) ->
      R3(items: table.remove(records.items, key), total: records.total)
    Bumped3(amount) -> R3(items: records.items, total: records.total + amount)
    Ping3 -> records
  }
}

fn put3() -> tazuna.Command(R3, E3, Caller, Int, Nil) {
  tazuna.command(
    name: "put3",
    callers: [tazuna.Outside(User)],
    accepts: fn(key) { [#("small key", key < 10)] },
    decide: fn(ctx) {
      Ok([Put3(ctx.input, instant.add(ctx.now, duration.milliseconds(10)))])
    },
    ensures: fn(ctx, after: R3) {
      [
        #(
          "kept",
          table.get(after.items, ctx.input)
            == Some(instant.add(ctx.now, duration.milliseconds(10))),
        ),
      ]
    },
  )
}

fn del3() -> tazuna.Command(R3, E3, Caller, Int, Nil) {
  tazuna.command(
    name: "del3",
    callers: [tazuna.Outside(User)],
    accepts: fn(_key) { [] },
    decide: fn(ctx) { Ok([Del3(ctx.input)]) },
    ensures: fn(_ctx, _after) { [] },
  )
}

fn bump3() -> tazuna.Command(R3, E3, Caller, Int, Nil) {
  tazuna.command(
    name: "bump3",
    callers: [tazuna.Outside(User), tazuna.Own],
    accepts: fn(amount) { [#("positive", amount > 0)] },
    decide: fn(ctx) { Ok([Bumped3(ctx.input)]) },
    ensures: fn(ctx, after: R3) {
      [#("grows", after.total > ctx.records.total)]
    },
  )
}

fn watch3() -> tazuna.Machine(R3, E3, Int, Phase) {
  tazuna.machine(
    name: "watch3",
    instances: fn(records: R3) { table.keys(records.items) },
    initial: Idle,
    on: fn(ctx, event) {
      case ctx.state, event {
        Idle, Put3(key, _) if key == ctx.key -> tazuna.Enter(Waiting)
        _, _ -> tazuna.Stay
      }
    },
    timer: tazuna.timer(
      due: fn(ctx: TimerContext(R3, Int, Phase)) {
        case ctx.state, table.get(ctx.records.items, ctx.key) {
          Waiting, Some(at) -> Some(tazuna.Timer(at: at, enter: Pinging))
          _, _ -> None
        }
      },
      firing: tazuna.late_by_at_most(duration.milliseconds(0)),
    ),
    effect: fn(ctx) {
      case ctx.state {
        Pinging ->
          Some(
            tazuna.request_command(
              command: send(),
              input: ctx.key,
              on_answer: fn(answer) {
                case answer {
                  Ok(Nil) -> [Ping3]
                  Error(_) -> []
                }
              },
            ),
          )
        _ -> None
      }
    },
    invariants: fn(ctx) { [#("key is small", ctx.key < 10)] },
  )
}

fn again3() -> tazuna.Reaction(R3, E3) {
  tazuna.reaction(name: "again3", react: fn(_ctx, event) {
    case event {
      Put3(key, _) -> [
        tazuna.send_command(
          command: bump3(),
          input: key,
          on_answer: fn(_answer) { [] },
        ),
      ]
      _ -> []
    }
  })
}

fn invariants3(records: R3) -> tazuna.Rules {
  [
    #("total not negative", records.total >= 0),
    #("few items", table.size(records.items) <= 2),
  ]
}

fn a_put_is_pinged3() -> tazuna.Response(R3, E3) {
  tazuna.response(
    name: "a put is pinged",
    after: fn(event) {
      case event {
        Put3(_, _) -> True
        _ -> False
      }
    },
    then: fn(_trigger, event) {
      case event {
        Ping3 -> True
        _ -> False
      }
    },
    within: duration.milliseconds(20),
    deadline: fn(records: R3, trigger) {
      case trigger {
        Put3(key, _) -> table.get(records.items, key)
        _ -> None
      }
    },
  )
}

fn a_positive_put_is_bumped3() -> tazuna.Response(R3, E3) {
  tazuna.response(
    name: "a positive put is bumped",
    after: fn(event) {
      case event {
        Put3(key, _) -> key > 0
        _ -> False
      }
    },
    then: fn(_trigger, event) {
      case event {
        Bumped3(_) -> True
        _ -> False
      }
    },
    within: duration.milliseconds(0),
    deadline: fn(_records, _trigger) { None },
  )
}

fn scope3() -> tazuna.Scope {
  tazuna.scope(
    service: s3(),
    creates: [
      tazuna.create(table: fn(records: R3) { records.items }, at_most: 2),
    ],
    others_at_most: 2,
    steps: 5,
    explore_depth: 0,
    explore_states: 1,
    waits: [],
    values: [],
  )
}

fn s4() -> tazuna.Service(R4) {
  tazuna.service(
    name: "s4",
    init: R4(items: table.new(), total: 0),
    apply: apply4,
    subscribes: [tazuna.subscribe(to: tick(), wrap: Bumped4)],
    declares: [
      tazuna.declare_command(put4()),
      tazuna.declare_command(del4()),
      tazuna.declare_command(bump4()),
    ],
    machines: [tazuna.erase_machine(watch4())],
    reactions: [again4()],
    invariants: invariants4,
    responses: [a_put_is_pinged4(), a_positive_put_is_bumped4()],
    cascade: 2,
    scenarios: [],
  )
}

fn apply4(ctx: ApplyContext(R4), event: E4) -> R4 {
  let records = ctx.records
  case event {
    Put4(key, value) ->
      R4(items: table.insert(records.items, key, value), total: records.total)
    Del4(key) ->
      R4(items: table.remove(records.items, key), total: records.total)
    Bumped4(amount) -> R4(items: records.items, total: records.total + amount)
    Ping4 -> records
  }
}

fn put4() -> tazuna.Command(R4, E4, Caller, Int, Nil) {
  tazuna.command(
    name: "put4",
    callers: [tazuna.Outside(User)],
    accepts: fn(key) { [#("small key", key < 10)] },
    decide: fn(ctx) {
      Ok([Put4(ctx.input, instant.add(ctx.now, duration.milliseconds(10)))])
    },
    ensures: fn(ctx, after: R4) {
      [
        #(
          "kept",
          table.get(after.items, ctx.input)
            == Some(instant.add(ctx.now, duration.milliseconds(10))),
        ),
      ]
    },
  )
}

fn del4() -> tazuna.Command(R4, E4, Caller, Int, Nil) {
  tazuna.command(
    name: "del4",
    callers: [tazuna.Outside(User)],
    accepts: fn(_key) { [] },
    decide: fn(ctx) { Ok([Del4(ctx.input)]) },
    ensures: fn(_ctx, _after) { [] },
  )
}

fn bump4() -> tazuna.Command(R4, E4, Caller, Int, Nil) {
  tazuna.command(
    name: "bump4",
    callers: [tazuna.Outside(User), tazuna.Own],
    accepts: fn(amount) { [#("positive", amount > 0)] },
    decide: fn(ctx) { Ok([Bumped4(ctx.input)]) },
    ensures: fn(ctx, after: R4) {
      [#("grows", after.total > ctx.records.total)]
    },
  )
}

fn watch4() -> tazuna.Machine(R4, E4, Int, Phase) {
  tazuna.machine(
    name: "watch4",
    instances: fn(records: R4) { table.keys(records.items) },
    initial: Idle,
    on: fn(ctx, event) {
      case ctx.state, event {
        Idle, Put4(key, _) if key == ctx.key -> tazuna.Enter(Waiting)
        _, _ -> tazuna.Stay
      }
    },
    timer: tazuna.timer(
      due: fn(ctx: TimerContext(R4, Int, Phase)) {
        case ctx.state, table.get(ctx.records.items, ctx.key) {
          Waiting, Some(at) -> Some(tazuna.Timer(at: at, enter: Pinging))
          _, _ -> None
        }
      },
      firing: tazuna.late_by_at_most(duration.milliseconds(0)),
    ),
    effect: fn(ctx) {
      case ctx.state {
        Pinging ->
          Some(
            tazuna.request_command(
              command: send(),
              input: ctx.key,
              on_answer: fn(answer) {
                case answer {
                  Ok(Nil) -> [Ping4]
                  Error(_) -> []
                }
              },
            ),
          )
        _ -> None
      }
    },
    invariants: fn(ctx) { [#("key is small", ctx.key < 10)] },
  )
}

fn again4() -> tazuna.Reaction(R4, E4) {
  tazuna.reaction(name: "again4", react: fn(_ctx, event) {
    case event {
      Put4(key, _) -> [
        tazuna.send_command(
          command: bump4(),
          input: key,
          on_answer: fn(_answer) { [] },
        ),
      ]
      _ -> []
    }
  })
}

fn invariants4(records: R4) -> tazuna.Rules {
  [
    #("total not negative", records.total >= 0),
    #("few items", table.size(records.items) <= 2),
  ]
}

fn a_put_is_pinged4() -> tazuna.Response(R4, E4) {
  tazuna.response(
    name: "a put is pinged",
    after: fn(event) {
      case event {
        Put4(_, _) -> True
        _ -> False
      }
    },
    then: fn(_trigger, event) {
      case event {
        Ping4 -> True
        _ -> False
      }
    },
    within: duration.milliseconds(20),
    deadline: fn(records: R4, trigger) {
      case trigger {
        Put4(key, _) -> table.get(records.items, key)
        _ -> None
      }
    },
  )
}

fn a_positive_put_is_bumped4() -> tazuna.Response(R4, E4) {
  tazuna.response(
    name: "a positive put is bumped",
    after: fn(event) {
      case event {
        Put4(key, _) -> key > 0
        _ -> False
      }
    },
    then: fn(_trigger, event) {
      case event {
        Bumped4(_) -> True
        _ -> False
      }
    },
    within: duration.milliseconds(0),
    deadline: fn(_records, _trigger) { None },
  )
}

fn scope4() -> tazuna.Scope {
  tazuna.scope(
    service: s4(),
    creates: [
      tazuna.create(table: fn(records: R4) { records.items }, at_most: 2),
    ],
    others_at_most: 2,
    steps: 5,
    explore_depth: 0,
    explore_states: 1,
    waits: [],
    values: [],
  )
}

fn s5() -> tazuna.Service(R5) {
  tazuna.service(
    name: "s5",
    init: R5(items: table.new(), total: 0),
    apply: apply5,
    subscribes: [tazuna.subscribe(to: tick(), wrap: Bumped5)],
    declares: [
      tazuna.declare_command(put5()),
      tazuna.declare_command(del5()),
      tazuna.declare_command(bump5()),
    ],
    machines: [tazuna.erase_machine(watch5())],
    reactions: [again5()],
    invariants: invariants5,
    responses: [a_put_is_pinged5(), a_positive_put_is_bumped5()],
    cascade: 2,
    scenarios: [],
  )
}

fn apply5(ctx: ApplyContext(R5), event: E5) -> R5 {
  let records = ctx.records
  case event {
    Put5(key, value) ->
      R5(items: table.insert(records.items, key, value), total: records.total)
    Del5(key) ->
      R5(items: table.remove(records.items, key), total: records.total)
    Bumped5(amount) -> R5(items: records.items, total: records.total + amount)
    Ping5 -> records
  }
}

fn put5() -> tazuna.Command(R5, E5, Caller, Int, Nil) {
  tazuna.command(
    name: "put5",
    callers: [tazuna.Outside(User)],
    accepts: fn(key) { [#("small key", key < 10)] },
    decide: fn(ctx) {
      Ok([Put5(ctx.input, instant.add(ctx.now, duration.milliseconds(10)))])
    },
    ensures: fn(ctx, after: R5) {
      [
        #(
          "kept",
          table.get(after.items, ctx.input)
            == Some(instant.add(ctx.now, duration.milliseconds(10))),
        ),
      ]
    },
  )
}

fn del5() -> tazuna.Command(R5, E5, Caller, Int, Nil) {
  tazuna.command(
    name: "del5",
    callers: [tazuna.Outside(User)],
    accepts: fn(_key) { [] },
    decide: fn(ctx) { Ok([Del5(ctx.input)]) },
    ensures: fn(_ctx, _after) { [] },
  )
}

fn bump5() -> tazuna.Command(R5, E5, Caller, Int, Nil) {
  tazuna.command(
    name: "bump5",
    callers: [tazuna.Outside(User), tazuna.Own],
    accepts: fn(amount) { [#("positive", amount > 0)] },
    decide: fn(ctx) { Ok([Bumped5(ctx.input)]) },
    ensures: fn(ctx, after: R5) {
      [#("grows", after.total > ctx.records.total)]
    },
  )
}

fn watch5() -> tazuna.Machine(R5, E5, Int, Phase) {
  tazuna.machine(
    name: "watch5",
    instances: fn(records: R5) { table.keys(records.items) },
    initial: Idle,
    on: fn(ctx, event) {
      case ctx.state, event {
        Idle, Put5(key, _) if key == ctx.key -> tazuna.Enter(Waiting)
        _, _ -> tazuna.Stay
      }
    },
    timer: tazuna.timer(
      due: fn(ctx: TimerContext(R5, Int, Phase)) {
        case ctx.state, table.get(ctx.records.items, ctx.key) {
          Waiting, Some(at) -> Some(tazuna.Timer(at: at, enter: Pinging))
          _, _ -> None
        }
      },
      firing: tazuna.late_by_at_most(duration.milliseconds(0)),
    ),
    effect: fn(ctx) {
      case ctx.state {
        Pinging ->
          Some(
            tazuna.request_command(
              command: send(),
              input: ctx.key,
              on_answer: fn(answer) {
                case answer {
                  Ok(Nil) -> [Ping5]
                  Error(_) -> []
                }
              },
            ),
          )
        _ -> None
      }
    },
    invariants: fn(ctx) { [#("key is small", ctx.key < 10)] },
  )
}

fn again5() -> tazuna.Reaction(R5, E5) {
  tazuna.reaction(name: "again5", react: fn(_ctx, event) {
    case event {
      Put5(key, _) -> [
        tazuna.send_command(
          command: bump5(),
          input: key,
          on_answer: fn(_answer) { [] },
        ),
      ]
      _ -> []
    }
  })
}

fn invariants5(records: R5) -> tazuna.Rules {
  [
    #("total not negative", records.total >= 0),
    #("few items", table.size(records.items) <= 2),
  ]
}

fn a_put_is_pinged5() -> tazuna.Response(R5, E5) {
  tazuna.response(
    name: "a put is pinged",
    after: fn(event) {
      case event {
        Put5(_, _) -> True
        _ -> False
      }
    },
    then: fn(_trigger, event) {
      case event {
        Ping5 -> True
        _ -> False
      }
    },
    within: duration.milliseconds(20),
    deadline: fn(records: R5, trigger) {
      case trigger {
        Put5(key, _) -> table.get(records.items, key)
        _ -> None
      }
    },
  )
}

fn a_positive_put_is_bumped5() -> tazuna.Response(R5, E5) {
  tazuna.response(
    name: "a positive put is bumped",
    after: fn(event) {
      case event {
        Put5(key, _) -> key > 0
        _ -> False
      }
    },
    then: fn(_trigger, event) {
      case event {
        Bumped5(_) -> True
        _ -> False
      }
    },
    within: duration.milliseconds(0),
    deadline: fn(_records, _trigger) { None },
  )
}

fn scope5() -> tazuna.Scope {
  tazuna.scope(
    service: s5(),
    creates: [
      tazuna.create(table: fn(records: R5) { records.items }, at_most: 2),
    ],
    others_at_most: 2,
    steps: 5,
    explore_depth: 0,
    explore_states: 1,
    waits: [],
    values: [],
  )
}

fn s6() -> tazuna.Service(R6) {
  tazuna.service(
    name: "s6",
    init: R6(items: table.new(), total: 0),
    apply: apply6,
    subscribes: [tazuna.subscribe(to: tick(), wrap: Bumped6)],
    declares: [
      tazuna.declare_command(put6()),
      tazuna.declare_command(del6()),
      tazuna.declare_command(bump6()),
    ],
    machines: [tazuna.erase_machine(watch6())],
    reactions: [again6()],
    invariants: invariants6,
    responses: [a_put_is_pinged6(), a_positive_put_is_bumped6()],
    cascade: 2,
    scenarios: [],
  )
}

fn apply6(ctx: ApplyContext(R6), event: E6) -> R6 {
  let records = ctx.records
  case event {
    Put6(key, value) ->
      R6(items: table.insert(records.items, key, value), total: records.total)
    Del6(key) ->
      R6(items: table.remove(records.items, key), total: records.total)
    Bumped6(amount) -> R6(items: records.items, total: records.total + amount)
    Ping6 -> records
  }
}

fn put6() -> tazuna.Command(R6, E6, Caller, Int, Nil) {
  tazuna.command(
    name: "put6",
    callers: [tazuna.Outside(User)],
    accepts: fn(key) { [#("small key", key < 10)] },
    decide: fn(ctx) {
      Ok([Put6(ctx.input, instant.add(ctx.now, duration.milliseconds(10)))])
    },
    ensures: fn(ctx, after: R6) {
      [
        #(
          "kept",
          table.get(after.items, ctx.input)
            == Some(instant.add(ctx.now, duration.milliseconds(10))),
        ),
      ]
    },
  )
}

fn del6() -> tazuna.Command(R6, E6, Caller, Int, Nil) {
  tazuna.command(
    name: "del6",
    callers: [tazuna.Outside(User)],
    accepts: fn(_key) { [] },
    decide: fn(ctx) { Ok([Del6(ctx.input)]) },
    ensures: fn(_ctx, _after) { [] },
  )
}

fn bump6() -> tazuna.Command(R6, E6, Caller, Int, Nil) {
  tazuna.command(
    name: "bump6",
    callers: [tazuna.Outside(User), tazuna.Own],
    accepts: fn(amount) { [#("positive", amount > 0)] },
    decide: fn(ctx) { Ok([Bumped6(ctx.input)]) },
    ensures: fn(ctx, after: R6) {
      [#("grows", after.total > ctx.records.total)]
    },
  )
}

fn watch6() -> tazuna.Machine(R6, E6, Int, Phase) {
  tazuna.machine(
    name: "watch6",
    instances: fn(records: R6) { table.keys(records.items) },
    initial: Idle,
    on: fn(ctx, event) {
      case ctx.state, event {
        Idle, Put6(key, _) if key == ctx.key -> tazuna.Enter(Waiting)
        _, _ -> tazuna.Stay
      }
    },
    timer: tazuna.timer(
      due: fn(ctx: TimerContext(R6, Int, Phase)) {
        case ctx.state, table.get(ctx.records.items, ctx.key) {
          Waiting, Some(at) -> Some(tazuna.Timer(at: at, enter: Pinging))
          _, _ -> None
        }
      },
      firing: tazuna.late_by_at_most(duration.milliseconds(0)),
    ),
    effect: fn(ctx) {
      case ctx.state {
        Pinging ->
          Some(
            tazuna.request_command(
              command: send(),
              input: ctx.key,
              on_answer: fn(answer) {
                case answer {
                  Ok(Nil) -> [Ping6]
                  Error(_) -> []
                }
              },
            ),
          )
        _ -> None
      }
    },
    invariants: fn(ctx) { [#("key is small", ctx.key < 10)] },
  )
}

fn again6() -> tazuna.Reaction(R6, E6) {
  tazuna.reaction(name: "again6", react: fn(_ctx, event) {
    case event {
      Put6(key, _) -> [
        tazuna.send_command(
          command: bump6(),
          input: key,
          on_answer: fn(_answer) { [] },
        ),
      ]
      _ -> []
    }
  })
}

fn invariants6(records: R6) -> tazuna.Rules {
  [
    #("total not negative", records.total >= 0),
    #("few items", table.size(records.items) <= 2),
  ]
}

fn a_put_is_pinged6() -> tazuna.Response(R6, E6) {
  tazuna.response(
    name: "a put is pinged",
    after: fn(event) {
      case event {
        Put6(_, _) -> True
        _ -> False
      }
    },
    then: fn(_trigger, event) {
      case event {
        Ping6 -> True
        _ -> False
      }
    },
    within: duration.milliseconds(20),
    deadline: fn(records: R6, trigger) {
      case trigger {
        Put6(key, _) -> table.get(records.items, key)
        _ -> None
      }
    },
  )
}

fn a_positive_put_is_bumped6() -> tazuna.Response(R6, E6) {
  tazuna.response(
    name: "a positive put is bumped",
    after: fn(event) {
      case event {
        Put6(key, _) -> key > 0
        _ -> False
      }
    },
    then: fn(_trigger, event) {
      case event {
        Bumped6(_) -> True
        _ -> False
      }
    },
    within: duration.milliseconds(0),
    deadline: fn(_records, _trigger) { None },
  )
}

fn scope6() -> tazuna.Scope {
  tazuna.scope(
    service: s6(),
    creates: [
      tazuna.create(table: fn(records: R6) { records.items }, at_most: 2),
    ],
    others_at_most: 2,
    steps: 5,
    explore_depth: 0,
    explore_states: 1,
    waits: [],
    values: [],
  )
}

fn mail() -> tazuna.External {
  tazuna.external(name: "mail", declares: [
    tazuna.declare_external_command(send()),
    tazuna.declare_source(tick()),
  ])
}

fn send() -> tazuna.ExternalCommand(Int, Nil, Nil) {
  tazuna.external_command(name: "send")
}

fn tick() -> tazuna.Source(Int) {
  tazuna.source(name: "tick")
}
