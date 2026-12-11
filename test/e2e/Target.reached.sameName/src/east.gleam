//// The east's command `send`: `west` defines another of the same name and type.

import tazuna

pub fn send() -> tazuna.ExternalCommand(Int, Nil, tazuna.Never) {
  tazuna.external_command()
}
