import specs/tasks/todo_list
import specs/tasks/topics
import tazuna

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [todo_list.service()], externals: [mailer()])
}

fn mailer() -> tazuna.External {
  tazuna.external(
    "mailer",
    inputs: [tazuna.receives(from: topics.mails())],
    outputs: [],
    deadlines: [],
  )
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: 2, except: [], values: [])
}
