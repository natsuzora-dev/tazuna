//// A todo service: users add tasks and complete them, and an hour after a
//// task is added, if it is still open, the service mails a reminder.

import gleam/option
import tazuna
import tazuna/duration
import tazuna/instant
import tazuna/table

pub type Task {
  Task(title: String, reminder: Reminder)
}

pub type Reminder {
  Pending(at: instant.Instant)
  Sent
}

/// The open tasks. Completing a task removes it.
pub type Data {
  Data(tasks: table.Table(tazuna.Id, Task))
}

pub type Event {
  Added(task: tazuna.Id, title: String)
  Completed(task: tazuna.Id)
  Reminded(task: tazuna.Id, title: String)
}

pub type Caller {
  User
}

pub type Rejection {
  NoSuchTask
}

pub type Phase {
  Waiting
  Due
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(service())], externals: [
    mailer(),
  ])
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    try_limit: 100_000,
    budgets: tazuna.budgets(
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      scope(),
    ],
  )
}

fn service() -> tazuna.Service(Data) {
  tazuna.service(
    name: "todo",
    initial: Data(tasks: table.new()),
    apply: apply,
    declarations: [
      tazuna.declare_command(add()),
      tazuna.declare_command(complete()),
      tazuna.declare_command(remind()),
      tazuna.declare_query(open_tasks()),
    ],
    subscriptions: [],
    machines: [tazuna.any_machine(reminder())],
    reactions: [mail()],
    invariants: invariants(),
    deadlines: [an_added_task_is_reminded_or_done_in_time()],
    cascade_limit: 2,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  let data = ctx.data
  case event {
    Added(id, title) ->
      Data(tasks: table.insert(
        data.tasks,
        id,
        Task(
          title: title,
          reminder: Pending(at: instant.add(ctx.now, time_to_remind())),
        ),
      ))
    Completed(id) -> Data(tasks: table.delete(data.tasks, id))
    Reminded(id, _title) ->
      case table.get(data.tasks, id) {
        Ok(task) ->
          Data(tasks: table.insert(data.tasks, id, Task(..task, reminder: Sent)))
        Error(Nil) -> data
      }
  }
}

/// The task a run of `add` makes, from its source of new ids.
fn new_task(fresh: tazuna.Fresh) -> tazuna.Id {
  tazuna.fresh(fresh, "task")
}

fn time_to_remind() -> duration.Duration {
  duration.hours(1)
}

fn add() -> tazuna.Command(
  Data,
  Event,
  Caller,
  String,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [
      tazuna.rule("title_is_not_empty", fn(title: String) { title != "" }),
    ],
    decide: fn(ctx) { Ok([Added(new_task(ctx.fresh), ctx.payload)]) },
    ensures: [
      tazuna.rule(
        "the_new_task_is_open",
        fn(after: tazuna.After(Data, Caller, String)) {
          table.get(after.data.tasks, new_task(after.ctx.fresh))
          == Ok(Task(
            title: after.ctx.payload,
            reminder: Pending(at: instant.add(after.ctx.now, time_to_remind())),
          ))
        },
      ),
    ],
  )
}

fn complete() -> tazuna.Command(
  Data,
  Event,
  Caller,
  tazuna.Id,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, tazuna.Id)) {
      use _task <- table.lookup(ctx.data.tasks, ctx.payload, or: NoSuchTask)
      Ok([Completed(ctx.payload)])
    },
    ensures: [
      tazuna.rule(
        "the_task_is_gone",
        fn(after: tazuna.After(Data, Caller, tazuna.Id)) {
          table.get(after.data.tasks, after.ctx.payload) == Error(Nil)
        },
      ),
    ],
  )
}

fn remind() -> tazuna.Command(
  Data,
  Event,
  Caller,
  tazuna.Id,
  Rejection,
  tazuna.OwnAllowed,
) {
  tazuna.command(
    callers: tazuna.own(),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, tazuna.Id)) {
      use task <- table.lookup(ctx.data.tasks, ctx.payload, or: NoSuchTask)
      Ok([Reminded(ctx.payload, task.title)])
    },
    ensures: [],
  )
}

fn open_tasks() -> tazuna.Query(Data, Caller, Nil, Int, tazuna.OutsideOnly) {
  tazuna.query(
    callers: tazuna.outside(User, []),
    validates: [],
    resolve: fn(ctx: tazuna.QueryContext(Data, Caller, Nil)) {
      table.size(ctx.data.tasks)
    },
  )
}

fn reminder() -> tazuna.Machine(Data, Event, tazuna.Id, Phase) {
  tazuna.machine(
    name: "reminder",
    instances: fn(data: Data) {
      table.keys(
        table.filter(data.tasks, keeping: fn(_id, task) {
          task.reminder != Sent
        }),
      )
    },
    initial: Waiting,
    on: fn(_ctx, _event) { tazuna.Stay },
    timers: tazuna.timers(
      due: fn(ctx: tazuna.TimerContext(Data, tazuna.Id, Phase)) {
        case ctx.state, table.get(ctx.data.tasks, ctx.key) {
          Waiting, Ok(Task(reminder: Pending(at:), ..)) ->
            option.Some(tazuna.Timer(at:, enter: Due))
          _, _ -> option.None
        }
      },
      lateness: tazuna.late_by_at_most(lateness_bound()),
    ),
    entry: fn(ctx) {
      case ctx.state {
        Waiting -> []
        Due -> [
          tazuna.request_command(
            command: remind(),
            payload: ctx.key,
            on_response: fn(_response) { [] },
          ),
        ]
      }
    },
    invariants: [
      tazuna.rule(
        "a_due_reminder_went_out",
        fn(ctx: tazuna.MachineContext(Data, tazuna.Id, Phase)) {
          ctx.state == Waiting
        },
      ),
    ],
  )
}

/// A reminder job runs once a minute, so a reminder goes out at most a minute
/// after its time.
fn lateness_bound() -> duration.Duration {
  duration.minutes(1)
}

fn mail() -> tazuna.Reaction(Data, Event) {
  tazuna.reaction(name: "mail", react: fn(_ctx, event) {
    case event {
      Reminded(_id, title) -> [
        tazuna.request_external_command(
          command: send(),
          payload: Mail(subject: title),
          on_response: fn(_response) { [] },
        ),
      ]
      _ -> []
    }
  })
}

fn invariants() -> List(tazuna.Rule(Data)) {
  [
    tazuna.rule("no_title_is_empty", fn(data: Data) {
      table.all(data.tasks, satisfying: fn(_id, task) { task.title != "" })
    }),
  ]
}

fn an_added_task_is_reminded_or_done_in_time() -> tazuna.Deadline(Data, Event) {
  tazuna.deadline(
    name: "an_added_task_is_reminded_or_done_in_time",
    after: fn(event) {
      case event {
        Added(..) -> True
        _ -> False
      }
    },
    then: fn(trigger, event) {
      case trigger, event {
        Added(task:, ..), Reminded(task: reminded, ..) -> reminded == task
        Added(task:, ..), Completed(task: done) -> done == task
        _, _ -> False
      }
    },
    within: duration.add(time_to_remind(), lateness_bound()),
    at: fn(data: Data, trigger) {
      case trigger {
        Added(task:, ..) ->
          case table.get(data.tasks, task) {
            Ok(Task(reminder: Pending(at:), ..)) ->
              option.Some(instant.add(at, lateness_bound()))
            Ok(Task(reminder: Sent, ..)) | Error(Nil) -> option.None
          }
        _ -> option.None
      }
    },
  )
}

fn scope() -> tazuna.Scope {
  tazuna.scope(
    service: service(),
    bounds: tazuna.bounds(max_items: 2, except: [
      tazuna.bound(
        of: tazuna.table_field(fn(data: Data) { data.tasks }),
        max_items: 2,
      ),
    ]),
    explore: tazuna.explore(
      max_depth: 7,
      max_states: 10_000,
      items_at_most: 2,
      advances: [time_to_remind()],
      values: [
        tazuna.values(
          of: tazuna.command_input(add()),
          ints: [],
          strings: ["Buy milk"],
          dates: [],
          outside_ids: 0,
        ),
        tazuna.values(
          of: tazuna.command_input(complete()),
          ints: [],
          strings: [],
          dates: [],
          outside_ids: 1,
        ),
      ],
    ),
    search: tazuna.search(max_steps: 3),
  )
}

pub type Mail {
  Mail(subject: String)
}

pub type Bounced {
  Bounced
}

fn mailer() -> tazuna.External {
  tazuna.external(name: "mailer", declarations: [
    tazuna.declare_external_command(send()),
  ])
}

fn send() -> tazuna.ExternalCommand(Mail, Nil, Bounced) {
  tazuna.external_command()
}
