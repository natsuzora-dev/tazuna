//// The west's command `send`: `east` defines another of the same name and type.

import tazuna

pub fn send() -> tazuna.ExternalCommand(Int, Nil, tazuna.Never) {
  tazuna.external_command()
}
