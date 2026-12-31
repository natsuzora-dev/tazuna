//// Users add tasks and complete them. An hour after a task is added, if it is
//// still open, a reminder is mailed.

import gleam/option.{None, Some}
import specs/to_do/topics.{Mail}
import tazuna.{
  type Ask, type Change, type Deadline, type Id, type Input, type Output,
  type OwnPast, type Row, type Rule, type Service, type Step, type Timed, AtMost,
}
import tazuna/bag
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

/// The open tasks. Completing a task removes it.
pub type Data {
  Data(tasks: Table(Id, Task))
}

pub type Task {
  Task(title: String, reminder: Reminder)
}

pub type Reminder {
  Pending(at: Instant)
  Sent
}

pub type Event {
  Added(task: Id, title: String, remind_at: Instant)
  Completed(task: Id)
  Reminded(task: Id, title: String)
}

pub type User {
  User
}

pub type Refusal {
  NoSuchTask
}

pub fn service() -> Service {
  tazuna.service(
    "todo",
    start: Data(tasks: table.new()),
    apply: apply,
    inputs: [add(), complete(), open_tasks(), remind()],
    outputs: [send_mails()],
    always: [no_title_is_empty(), an_added_task_waits_or_is_settled()],
    deadlines: [],
    own_deadlines: [an_added_task_is_reminded_or_done_in_time()],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    Added(task:, title:, remind_at:) ->
      Data(tasks: table.insert(
        data.tasks,
        task,
        Task(title:, reminder: Pending(at: remind_at)),
      ))
    Completed(task:) -> Data(tasks: table.delete(data.tasks, task))
    Reminded(task:, title:) ->
      Data(tasks: table.insert(data.tasks, task, Task(title:, reminder: Sent)))
  }
}

fn time_to_remind() -> duration.Duration {
  duration.hours(1)
}

/// The job that mails runs once a minute.
fn lateness() -> duration.Duration {
  duration.minutes(1)
}

// Inputs

fn add() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == User },
    requires: [title_is_not_empty()],
    events: fn(_data, ask: Ask(User, String), step: Step) {
      Ok([
        Added(
          tazuna.new_id(step, "task"),
          title: ask.what,
          remind_at: instant.add(step.now, time_to_remind()),
        ),
      ])
    },
    ensures: [the_new_task_is_open()],
  )
}

fn title_is_not_empty() -> Rule(fn(String) -> Bool) {
  tazuna.rule(fn(title) { title != "" })
}

fn the_new_task_is_open() -> Rule(
  fn(Change(Data), Ask(User, String), Step) -> Bool,
) {
  tazuna.rule(fn(change: Change(Data), ask: Ask(User, String), step: Step) {
    table.get(change.after.tasks, tazuna.new_id(step, "task"))
    == Ok(Task(
      title: ask.what,
      reminder: Pending(at: instant.add(step.now, time_to_remind())),
    ))
  })
}

fn complete() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == User },
    requires: [],
    events: fn(data: Data, ask: Ask(User, Id), _step) {
      case table.get(data.tasks, ask.what) {
        Ok(_) -> Ok([Completed(ask.what)])
        Error(Nil) -> Error(NoSuchTask)
      }
    },
    ensures: [the_task_is_gone()],
  )
}

fn the_task_is_gone() -> Rule(fn(Change(Data), Ask(User, Id), Step) -> Bool) {
  tazuna.rule(fn(change: Change(Data), ask: Ask(User, Id), _step) {
    table.get(change.after.tasks, ask.what) == Error(Nil)
  })
}

fn open_tasks() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask: Ask(User, Nil)) { ask.who == User },
    requires: [],
    result: fn(data: Data, _ask, _now) { table.size(data.tasks) },
  )
}

fn remind() -> Input(Data, Event) {
  tazuna.on_timer(
    rows: fn(data: Data) { data.tasks },
    due: fn(task: Task) {
      case task.reminder {
        Pending(at:) -> Some(at)
        Sent -> None
      }
    },
    late_by: AtMost(lateness()),
    events: fn(_data, row: Row(Id, Task), _step) {
      [Reminded(row.key, title: row.value.title)]
    },
  )
}

// Outputs

fn send_mails() -> Output(Data, Event) {
  tazuna.send(
    to: topics.mails(),
    messages: fn(event) {
      case event {
        Reminded(title:, ..) -> bag.from_list([Mail(subject: title)])
        _ -> bag.from_list([])
      }
    },
    promises: [],
  )
}

// What always holds

fn no_title_is_empty() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _past) {
    table.all(data.tasks, satisfying: fn(_id, task) { task.title != "" })
  })
}

fn an_added_task_waits_or_is_settled() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, past: OwnPast(Event)) {
    bag.all(past.events, satisfying: fn(sent: Timed(Event)) {
      case sent.message {
        Added(task:, title:, ..) ->
          is_settled(past, task)
          || table.get(data.tasks, task)
          == Ok(Task(
            title:,
            reminder: Pending(at: instant.add(sent.at, time_to_remind())),
          ))
        _ -> True
      }
    })
  })
}

fn is_settled(past: OwnPast(Event), task: Id) -> Bool {
  bag.any(past.events, satisfying: fn(sent: Timed(Event)) {
    case sent.message {
      Completed(task: done) -> done == task
      Reminded(task: reminded, ..) -> reminded == task
      Added(..) -> False
    }
  })
}

// What must happen in time

fn an_added_task_is_reminded_or_done_in_time() -> Deadline(OwnPast(Event)) {
  tazuna.deadline(
    after: tazuna.own_events(),
    by: fn(event: Event, at) {
      case event {
        Added(..) ->
          Some(instant.add(at, duration.add(time_to_remind(), lateness())))
        _ -> None
      }
    },
    done: fn(event: Event, past: OwnPast(Event)) {
      is_settled(past, event.task)
    },
  )
}
