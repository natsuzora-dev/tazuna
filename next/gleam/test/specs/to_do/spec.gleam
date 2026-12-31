import specs/to_do/tasks
import specs/to_do/topics
import tazuna

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tasks.service()], externals: [topics.mailer()])
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: 2, except: [], values: [])
}
