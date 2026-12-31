//// Fermat's last theorem for five powers. z3 works on each until its limit and
//// has no answer, so for seconds it is there to be stopped.

import tazuna.{
  type Ask, type Input, type OwnPast, type Rule, type Service, type Step,
}

pub type Powers {
  Powers(a: Int, b: Int, c: Int)
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [powers()], externals: [])
}

fn powers() -> Service {
  tazuna.service(
    "powers",
    start: Powers(a: 1, b: 1, c: 1),
    apply: fn(_data: Powers, event: Powers) { event },
    inputs: [set()],
    outputs: [],
    always: [
      third_powers(),
      fourth_powers(),
      fifth_powers(),
      sixth_powers(),
      seventh_powers(),
    ],
    deadlines: [],
    own_deadlines: [],
  )
}

fn set() -> Input(Powers, Powers) {
  tazuna.on_command(
    allows: fn(_ask) { True },
    requires: [all_are_positive()],
    events: set_them,
    ensures: [],
  )
}

fn set_them(
  _data: Powers,
  ask: Ask(Nil, Powers),
  _step: Step,
) -> Result(List(Powers), Nil) {
  Ok([ask.what])
}

fn all_are_positive() -> Rule(fn(Powers) -> Bool) {
  tazuna.rule(fn(x: Powers) { x.a > 0 && x.b > 0 && x.c > 0 })
}

fn third(n: Int) -> Int {
  n * n * n
}

fn third_powers() -> Rule(fn(Powers, OwnPast(Powers)) -> Bool) {
  tazuna.rule(fn(x: Powers, _past) { third(x.a) + third(x.b) != third(x.c) })
}

fn fourth_powers() -> Rule(fn(Powers, OwnPast(Powers)) -> Bool) {
  tazuna.rule(fn(x: Powers, _past) {
    third(x.a) * x.a + third(x.b) * x.b != third(x.c) * x.c
  })
}

fn fifth_powers() -> Rule(fn(Powers, OwnPast(Powers)) -> Bool) {
  tazuna.rule(fn(x: Powers, _past) {
    third(x.a) * x.a * x.a + third(x.b) * x.b * x.b != third(x.c) * x.c * x.c
  })
}

fn sixth_powers() -> Rule(fn(Powers, OwnPast(Powers)) -> Bool) {
  tazuna.rule(fn(x: Powers, _past) {
    third(x.a) * third(x.a) + third(x.b) * third(x.b) != third(x.c) * third(x.c)
  })
}

fn seventh_powers() -> Rule(fn(Powers, OwnPast(Powers)) -> Bool) {
  tazuna.rule(fn(x: Powers, _past) {
    third(x.a) * third(x.a) * x.a + third(x.b) * third(x.b) * x.b
    != third(x.c) * third(x.c) * x.c
  })
}
