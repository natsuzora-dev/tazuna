import specs/clinic/appointments
import specs/clinic/reminders
import specs/clinic/topics.{type Reply}
import tazuna.{type Past, type Rule}
import tazuna/bag
import tazuna/instant.{type Instant}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [appointments.service(), reminders.service()],
    externals: [insurer(), text_company()],
  )
}

/// The insurer may never answer, so it owes no deadline.
fn insurer() -> tazuna.External {
  tazuna.external(
    "insurer",
    inputs: [tazuna.receives(from: topics.questions())],
    outputs: [
      tazuna.sends(to: topics.replies(), promises: [only_what_was_asked()]),
    ],
    deadlines: [],
  )
}

fn only_what_was_asked() -> Rule(fn(Reply, Instant, Past) -> Bool) {
  tazuna.rule(fn(reply: Reply, _sent_at, past) {
    bag.any(tazuna.history(past, topics.questions()), satisfying: fn(sent) {
      sent.message == reply.asked
    })
  })
}

fn text_company() -> tazuna.External {
  tazuna.external(
    "text_company",
    inputs: [tazuna.receives(from: topics.texts())],
    outputs: [],
    deadlines: [],
  )
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: 2, except: [], values: [])
}
