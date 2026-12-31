//// A todo service: users add tasks and complete them. An hour after a task
//// was added, if it is still open, the service mails a reminder.

import gleam/option.{type Option, None, Some}
import specs/tasks/topics.{Mail}
import tazuna.{
  type Ask, type Change, type Deadline, type Id, type Input, type Output,
  type OwnPast, type Row, type Rule, type Service, type Step, AtMost, Row,
}
import tazuna/bag
import tazuna/duration.{type Duration}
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

pub type Caller {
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
    inputs: [add(), complete(), open_tasks(), reminder_is_due()],
    outputs: [send_mails()],
    always: [no_title_is_empty(), an_added_task_waits_or_is_settled()],
    deadlines: [],
    own_deadlines: [an_added_task_is_reminded_or_done_in_time()],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    Added(task:, title:, remind_at:) -> {
      let reminder = Pending(at: remind_at)
      Data(tasks: table.insert(data.tasks, task, Task(title:, reminder:)))
    }
    Completed(task:) -> Data(tasks: table.delete(data.tasks, task))
    Reminded(task:, title:) ->
      Data(tasks: table.insert(data.tasks, task, Task(title:, reminder: Sent)))
  }
}

fn time_to_remind() -> Duration {
  duration.hours(1)
}

/// The reminder job runs once a minute.
fn lateness() -> Duration {
  duration.minutes(1)
}

// Inputs

fn add() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == User },
    requires: [title_is_not_empty()],
    events: fn(_data, ask: Ask(Caller, String), step: Step) {
      Ok([
        Added(
          task: tazuna.new_id(step, "task"),
          title: ask.what,
          remind_at: instant.add(step.now, time_to_remind()),
        ),
      ])
    },
    ensures: [the_new_task_is_open()],
  )
}

fn the_new_task_is_open() -> Rule(
  fn(Change(Data), Ask(Caller, String), Step) -> Bool,
) {
  tazuna.rule(fn(data: Change(Data), ask: Ask(Caller, String), step: Step) {
    let reminder = Pending(at: instant.add(step.now, time_to_remind()))
    table.get(data.after.tasks, tazuna.new_id(step, "task"))
    == Ok(Task(title: ask.what, reminder:))
  })
}

fn title_is_not_empty() -> Rule(fn(String) -> Bool) {
  tazuna.rule(fn(title: String) { title != "" })
}

fn complete() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == User },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      use _task <- table.lookup(data.tasks, ask.what, or: NoSuchTask)
      Ok([Completed(ask.what)])
    },
    ensures: [the_task_is_gone()],
  )
}

fn the_task_is_gone() -> Rule(fn(Change(Data), Ask(Caller, Id), Step) -> Bool) {
  tazuna.rule(fn(data: Change(Data), ask: Ask(Caller, Id), _step) {
    table.get(data.after.tasks, ask.what) == Error(Nil)
  })
}

fn open_tasks() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == User },
    requires: [],
    result: fn(data: Data, _ask: Ask(Caller, Nil), _now) {
      table.size(data.tasks)
    },
  )
}

fn reminder_is_due() -> Input(Data, Event) {
  tazuna.on_timer(
    rows: fn(data: Data) { data.tasks },
    due: fn(task: Task) -> Option(Instant) {
      case task.reminder {
        Pending(at:) -> Some(at)
        Sent -> None
      }
    },
    late_by: AtMost(lateness()),
    events: fn(_data, open: Row(Id, Task), _step) {
      let Row(key: task, value: Task(title:, ..)) = open
      [Reminded(task:, title:)]
    },
  )
}

// Outputs

fn send_mails() -> Output(Data, Event) {
  tazuna.send(
    to: topics.mails(),
    messages: fn(event) {
      bag.from_list(case event {
        Reminded(title:, ..) -> [Mail(subject: title)]
        Added(..) | Completed(..) -> []
      })
    },
    promises: [],
  )
}

// Always

fn no_title_is_empty() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own: OwnPast(Event)) {
    table.all(data.tasks, satisfying: fn(_id, task) { task.title != "" })
  })
}

/// So the timer still has every task that the deadline below speaks of.
fn an_added_task_waits_or_is_settled() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(own.events, satisfying: fn(event) {
      case event.message {
        Added(task:, title:, ..) -> {
          let reminder = Pending(at: instant.add(event.at, time_to_remind()))
          is_settled(own, task)
          || table.get(data.tasks, task) == Ok(Task(title:, reminder:))
        }
        Completed(..) | Reminded(..) -> True
      }
    })
  })
}

fn is_settled(own: OwnPast(Event), task: Id) -> Bool {
  bag.any(own.events, satisfying: fn(event) {
    case event.message {
      Reminded(task: settled, ..) | Completed(task: settled) -> settled == task
      Added(..) -> False
    }
  })
}

// Deadlines

fn an_added_task_is_reminded_or_done_in_time() -> Deadline(OwnPast(Event)) {
  tazuna.deadline(
    after: tazuna.own_events(),
    by: fn(event, added_at) {
      case event {
        Added(..) ->
          Some(instant.add(added_at, duration.add(time_to_remind(), lateness())))
        Completed(..) | Reminded(..) -> None
      }
    },
    done: fn(added: Event, own) { is_settled(own, added.task) },
  )
}
