//// The system that this runs on.

/// `Other` is every system that is neither Windows nor macOS, Linux among them.
pub type System {
  Windows
  Macos
  Other
}

/// The system, from Erlang's name of it, such as `darwin/aarch64`. The
/// prefixes are Erlang's family names, not read from the toolchain file:
/// a system no release ships, run with `TAZUNA_ENGINE`, still needs one.
pub fn this() -> System {
  case name() {
    "darwin/" <> _ -> Macos
    "nt/" <> _ -> Windows
    _ -> Other
  }
}

/// The system as Erlang names it, as the toolchain file writes it for each
/// platform.
pub fn name() -> String {
  system_name()
}

@external(erlang, "tazuna_launch_ffi", "system_name")
fn system_name() -> String
