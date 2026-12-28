import tazuna

/// Two externals of one name, so check refuses the spec and the runs of the
/// model before stay.
pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [], externals: [
    tazuna.external(name: "mail", declarations: []),
    tazuna.external(name: "mail", declarations: []),
  ])
}
