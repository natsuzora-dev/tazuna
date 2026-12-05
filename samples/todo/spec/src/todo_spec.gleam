//// A todo service: users add tasks and complete them, and an hour after a
//// task is added, if it is still open, the service mails a reminder.

import gleam/option.{None, Some}
import tazuna.{
  type ApplyContext, type CommandContext, type Id, type QueryContext,
  type TimerContext,
}
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

/// An open task: its title, when it is due for a reminder, and whether the
/// reminder went out.
pub type Task {
  Task(title: String, remind_at: Instant, reminded: Bool)
}

/// The open tasks. Completing a task removes it.
pub type Records {
  Records(tasks: Table(Id, Task))
}

pub type Event {
  Added(task: Id, title: String)
  Completed(task: Id)
  Reminded(task: Id, title: String)
}

pub type Caller {
  User
}

pub type Rejection {
  NoSuchTask
}

/// The phase of an open task's reminder.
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
  tazuna.model(resource_limit: 50_000_000, budgets: [], scopes: [scope()])
}

fn service() -> tazuna.Service(Records) {
  tazuna.service(
    name: "todo",
    initial: Records(tasks: table.new()),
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
    invariants: invariants,
    responses: [an_added_task_is_reminded_or_done_in_time()],
    cascade: 2,
    scenarios: [remind_the_open_task()],
  )
}

fn apply(ctx: ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event {
    Added(id, title) ->
      Records(tasks: table.insert(
        records.tasks,
        id,
        Task(
          title: title,
          remind_at: instant.add(ctx.now, time_to_remind()),
          reminded: False,
        ),
      ))
    Completed(id) -> Records(tasks: table.delete(records.tasks, id))
    Reminded(id, _title) ->
      case table.get(records.tasks, id) {
        Ok(task) ->
          Records(tasks: table.insert(
            records.tasks,
            id,
            Task(..task, reminded: True),
          ))
        Error(Nil) -> records
      }
  }
}

/// How long after a task is added its reminder is due.
fn time_to_remind() -> duration.Duration {
  duration.hours(1)
}

fn add() -> tazuna.Command(Records, Event, Caller, String, Rejection) {
  tazuna.command(
    name: "add",
    callers: [tazuna.Outside(User)],
    accepts: fn(title) { [#("title is not empty", title != "")] },
    decide: fn(ctx) { Ok([Added(tazuna.fresh(ctx.fresh, "task"), ctx.input)]) },
    ensures: fn(ctx, after: Records) {
      [
        #(
          "the new task is open",
          table.get(after.tasks, tazuna.fresh(ctx.fresh, "task"))
            == Ok(Task(
            title: ctx.input,
            remind_at: instant.add(ctx.now, time_to_remind()),
            reminded: False,
          )),
        ),
      ]
    },
  )
}

fn complete() -> tazuna.Command(Records, Event, Caller, Id, Rejection) {
  tazuna.command(
    name: "complete",
    callers: [tazuna.Outside(User)],
    accepts: fn(_id) { [] },
    decide: fn(ctx: CommandContext(Records, Caller, Id)) {
      use _task <- table.lookup(ctx.records.tasks, ctx.input, or: NoSuchTask)
      Ok([Completed(ctx.input)])
    },
    ensures: fn(ctx, after) {
      [
        #("the task is gone", table.get(after.tasks, ctx.input) == Error(Nil)),
      ]
    },
  )
}

fn remind() -> tazuna.Command(Records, Event, Caller, Id, Rejection) {
  tazuna.command(
    name: "remind",
    callers: [tazuna.Own],
    accepts: fn(_id) { [] },
    decide: fn(ctx: CommandContext(Records, Caller, Id)) {
      use task <- table.lookup(ctx.records.tasks, ctx.input, or: NoSuchTask)
      Ok([Reminded(ctx.input, task.title)])
    },
    ensures: fn(_ctx, _after) { [] },
  )
}

fn open_tasks() -> tazuna.Query(Records, Caller, Nil, Int) {
  tazuna.query(
    name: "open tasks",
    callers: [tazuna.Outside(User)],
    accepts: fn(_input) { [] },
    resolve: fn(ctx: QueryContext(Records, Caller, Nil)) {
      table.size(ctx.records.tasks)
    },
  )
}

/// One instance per open task whose reminder has not gone out. At the task's
/// `remind_at`, the reminder runs `remind`, so the log shows the reminder as a
/// `Reminded` event.
fn reminder() -> tazuna.Machine(Records, Event, Id, Phase) {
  tazuna.machine(
    name: "reminder",
    instances: fn(records: Records) {
      table.keys(
        table.filter(records.tasks, keeping: fn(_id, task) { !task.reminded }),
      )
    },
    initial: Waiting,
    on: fn(_ctx, _event) { tazuna.Stay },
    timers: tazuna.timers(
      due: fn(ctx: TimerContext(Records, Id, Phase)) {
        case ctx.state, table.get(ctx.records.tasks, ctx.key) {
          Waiting, Ok(task) ->
            Some(tazuna.Timer(at: task.remind_at, enter: Due))
          _, _ -> None
        }
      },
      firing: tazuna.late_by_at_most(firing_bound()),
    ),
    effect: fn(ctx) {
      case ctx.state {
        Waiting -> []
        Due -> [
          tazuna.send_command(
            command: remind(),
            input: ctx.key,
            on_answer: fn(_answer) { [] },
          ),
        ]
      }
    },
    invariants: fn(ctx) { [#("a due reminder went out", ctx.state == Waiting)] },
  )
}

/// A reminder job runs once a minute, so a reminder goes out at most a minute
/// after its time.
fn firing_bound() -> duration.Duration {
  duration.minutes(1)
}

/// Each due reminder goes to the mailer.
fn mail() -> tazuna.Reaction(Records, Event) {
  tazuna.reaction(name: "mail", react: fn(_ctx, event) {
    case event {
      Reminded(_id, title) -> [
        tazuna.request_command(
          command: send(),
          input: Mail(subject: title),
          on_answer: fn(_answer) { [] },
        ),
      ]
      _ -> []
    }
  })
}

fn invariants(records: Records) -> tazuna.Rules {
  [
    #(
      "no title is empty",
      table.all(records.tasks, satisfying: fn(_id, task) { task.title != "" }),
    ),
  ]
}

fn an_added_task_is_reminded_or_done_in_time() -> tazuna.Response(
  Records,
  Event,
) {
  tazuna.response(
    name: "an added task is reminded or done in time",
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
    within: duration.add(time_to_remind(), firing_bound()),
    deadline: fn(records: Records, trigger) {
      case trigger {
        Added(task:, ..) ->
          case table.get(records.tasks, task) {
            Ok(open) ->
              case open.reminded {
                True -> None
                False -> Some(instant.add(open.remind_at, firing_bound()))
              }
            Error(Nil) -> None
          }
        _ -> None
      }
    },
  )
}

/// An add with an empty title is Invalid on purpose, to show the rule's name
/// in the answer.
fn remind_the_open_task() -> tazuna.Scenario(Records, Event, Caller) {
  tazuna.scenario(name: "remind the open task", steps: [
    tazuna.step_command(command: add(), caller: User, input: ""),
    {
      use milk <- tazuna.step_command_then(
        command: add(),
        caller: User,
        input: "Buy milk",
      )
      [
        {
          use bank <- tazuna.step_command_then(
            command: add(),
            caller: User,
            input: "Call the bank",
          )
          [
            tazuna.step_command(
              command: complete(),
              caller: User,
              input: tazuna.fresh(milk, "task"),
            ),
            tazuna.step_query(query: open_tasks(), caller: User, input: Nil),
            tazuna.step_wait(for: time_to_remind()),
            tazuna.step_timer(
              machine: reminder(),
              key: tazuna.fresh(bank, "task"),
            ),
            tazuna.step_answer_command(
              command: send(),
              requester: tazuna.from_reaction(reaction: mail()),
              with: Ok(Nil),
            ),
          ]
        },
      ]
    },
  ])
}

fn scope() -> tazuna.Scope {
  tazuna.scope(
    service: service(),
    bounds: tazuna.bounds(at_most: 2, except: [
      tazuna.bound(
        of: tazuna.table_field(fn(records: Records) { records.tasks }),
        at_most: 2,
      ),
    ]),
    explore: tazuna.explore(
      depth: 6,
      states: 10_000,
      items_at_most: 2,
      waits: [time_to_remind()],
      values: [
        tazuna.values(of: tazuna.command_input(add()), try: [
          tazuna.strings(["Buy milk"]),
        ]),
        tazuna.values(of: tazuna.command_input(complete()), try: [
          tazuna.outside_ids(1),
        ]),
      ],
    ),
    search: tazuna.search(steps: 3),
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
  tazuna.external_command(name: "send")
}
