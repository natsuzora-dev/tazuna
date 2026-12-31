import specs/library/lending
import specs/library/mail
import specs/library/topics
import tazuna

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [lending.service(), mail.service()], externals: [post()])
}

fn post() -> tazuna.External {
  tazuna.external(
    "post",
    inputs: [tazuna.receives(from: topics.letters())],
    outputs: [],
    deadlines: [],
  )
}

pub fn small() -> tazuna.Model {
  tazuna.model(
    at_most: 2,
    except: [
      tazuna.limit(of: fn(data: lending.Data) { data.loans }, at_most: 3),
    ],
    values: [],
  )
}
