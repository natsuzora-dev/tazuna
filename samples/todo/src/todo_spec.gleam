//// A list of open tasks. A task that is still open an hour after it was
//// added gets one reminder by mail.

import gleam/option.{type Option, None, Some}
import tazuna.{
  type Ask, type Change, type Deadline, type External, type Id, type Input,
  type Model, type Output, type OwnPast, type Row, type Rule, type Service,
  type Spec, type Step, type Topic, AtMost,
}
import tazuna/bag
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub fn spec() -> Spec {
  tazuna.spec(services: [todo_list()], externals: [mail_provider()])
}

/// `explore` tries it with up to two tasks at a time.
pub fn small() -> Model {
  tazuna.model(at_most: 2, except: [], values: [])
}

pub type Data {
  Data(tasks: Table(Id, Task))
}

pub type Task {
  Task(title: String, reminder: Reminder)
}

pub type Reminder {
  Waiting(until: Instant)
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

pub type Mail {
  Mail(subject: String)
}

fn todo_list() -> Service {
  tazuna.service(
    "todo",
    start: Data(tasks: table.new()),
    apply: apply,
    inputs: [add(), complete(), remind()],
    outputs: [send_mail()],
    always: [no_title_is_empty(), a_task_waits_until_completed_or_reminded()],
    deadlines: [],
    own_deadlines: [a_task_is_completed_or_reminded_in_time()],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    Added(task:, title:, remind_at:) -> {
      let new = Task(title:, reminder: Waiting(until: remind_at))
      Data(tasks: table.insert(data.tasks, task, new))
    }
    Completed(task:) -> Data(tasks: table.delete(data.tasks, task))
    Reminded(task:, title:) -> {
      let reminded = Task(title:, reminder: Sent)
      Data(tasks: table.insert(data.tasks, task, reminded))
    }
  }
}

fn add() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == User },
    requires: [title_is_not_empty()],
    events: fn(_data, ask: Ask(Caller, String), step: Step) {
      let task = tazuna.new_id(step, "task")
      let remind_at = instant.add(step.now, duration.hours(1))
      Ok([Added(task:, title: ask.what, remind_at:)])
    },
    ensures: [],
  )
}

fn title_is_not_empty() -> Rule(fn(String) -> Bool) {
  tazuna.rule(fn(title) { title != "" })
}

fn complete() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == User },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      case table.get(data.tasks, ask.what) {
        Ok(_) -> Ok([Completed(task: ask.what)])
        Error(Nil) -> Error(NoSuchTask)
      }
    },
    ensures: [the_task_is_gone()],
  )
}

fn the_task_is_gone() -> Rule(fn(Change(Data), Ask(Caller, Id), Step) -> Bool) {
  tazuna.rule(fn(change: Change(Data), ask: Ask(Caller, Id), _step) {
    table.get(change.after.tasks, ask.what) == Error(Nil)
  })
}

/// The program looks for due reminders once a minute, so one may be that late.
fn remind() -> Input(Data, Event) {
  tazuna.on_timer(
    rows: fn(data: Data) { data.tasks },
    due: fn(task: Task) -> Option(Instant) {
      case task.reminder {
        Waiting(until:) -> Some(until)
        Sent -> None
      }
    },
    late_by: AtMost(duration.minutes(1)),
    events: fn(_data, row: Row(Id, Task), _step) {
      [Reminded(task: row.key, title: row.value.title)]
    },
  )
}

fn send_mail() -> Output(Data, Event) {
  tazuna.send(
    to: mails(),
    messages: fn(event) {
      case event {
        Reminded(title:, ..) -> bag.from_list([Mail(subject: title)])
        Added(..) | Completed(..) -> bag.from_list([])
      }
    },
    promises: [],
  )
}

fn no_title_is_empty() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _past) {
    table.all(data.tasks, satisfying: fn(_id, task) { task.title != "" })
  })
}

/// The deadline below rests on this: no open task is lost before its reminder.
fn a_task_waits_until_completed_or_reminded() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, past: OwnPast(Event)) {
    bag.all(past.events, satisfying: fn(event) {
      case event.message {
        Added(task:, title:, ..) -> {
          let until = instant.add(event.at, duration.hours(1))
          let waiting = Task(title:, reminder: Waiting(until:))
          table.get(data.tasks, task) == Ok(waiting)
          || is_completed_or_reminded(task, past)
        }
        Completed(..) | Reminded(..) -> True
      }
    })
  })
}

fn a_task_is_completed_or_reminded_in_time() -> Deadline(OwnPast(Event)) {
  tazuna.deadline(
    after: tazuna.own_events(),
    by: fn(event: Event, at: Instant) {
      case event {
        Added(..) -> Some(instant.add(at, duration.minutes(61)))
        Completed(..) | Reminded(..) -> None
      }
    },
    done: fn(added: Event, past: OwnPast(Event)) {
      is_completed_or_reminded(added.task, past)
    },
  )
}

fn is_completed_or_reminded(task: Id, past: OwnPast(Event)) -> Bool {
  bag.any(past.events, satisfying: fn(event) {
    case event.message {
      Completed(task: other) | Reminded(task: other, ..) -> other == task
      Added(..) -> False
    }
  })
}

fn mails() -> Topic(Mail) {
  tazuna.topic()
}

fn mail_provider() -> External {
  tazuna.external(
    "mail_provider",
    inputs: [tazuna.receives(from: mails())],
    outputs: [],
    deadlines: [],
  )
}
