//// The gateway lists the mailer's command.

import tazuna

pub type Gateway {
  Gateway
}

pub type Mailer {
  Mailer
}

fn send() -> tazuna.ExternalCommand(Mailer, String, Nil, Nil) {
  tazuna.external_command(name: "send")
}

pub fn gateway() -> tazuna.External {
  tazuna.external(
    owner: Gateway,
    name: "gateway",
    // mismatch
    declarations: [tazuna.declare_external_command(send())],
  )
}
