<p align="center"><img src="https://raw.githubusercontent.com/natsuzora-dev/tazuna/v0.9.0/docs/logo/logo.svg" alt="tazuna logo" width="128"></p>

# tazuna

tazuna checks the design of a service, and then whether your program follows it.
You describe the service in Gleam, with what must always hold (invariants) or happen in time (deadlines), and this is the spec.

**Does what I promise always hold?**
`prove` shows it for runs of any length, or leaves it undecided.
It stays within bounds, such as the most items a list may hold, which the spec's model sets.

**If not, how does it break?**
`explore` looks for a run that breaks it, but it does not try every run.

**Does my program do what the spec says?**
Your program records a trace of what it did, and `verify` compares it with the spec.

## Add it to a project

```sh
gleam add tazuna
```

The [README](https://github.com/natsuzora-dev/tazuna/blob/v0.9.0/README.md) writes a first spec and checks it.
The first run fetches the engine and z3 for your platform from the GitHub release of this version.

## Reference

The language's reference is the doc comments of [`tazuna` and its modules](https://hexdocs.pm/tazuna/tazuna.html).

## Use it with a coding agent

A spec project holds a skill for coding agents at `build/packages/tazuna/priv/skills/tazuna/SKILL.md`.
Copy it to your agent's skills directory.
It gives the order of work and what to do on each line.

## Where to read on

- [README](https://github.com/natsuzora-dev/tazuna/blob/v0.9.0/README.md): a first spec, and which command answers which question.
- [Todo tutorial](https://github.com/natsuzora-dev/tazuna/blob/v0.9.0/samples/todo/README.md): one small spec, every command.
- [Concepts](https://github.com/natsuzora-dev/tazuna/blob/v0.9.0/docs/concepts.md): before your own spec.
- [Shop sample](https://github.com/natsuzora-dev/tazuna/blob/v0.9.0/samples/shop/README.md): how to decide what to fix.
- [Traces](https://github.com/natsuzora-dev/tazuna/blob/v0.9.0/docs/traces.md): what your program must record.
- [Web recorder](https://github.com/natsuzora-dev/tazuna/blob/v0.9.0/samples/shop/web/README.md): writing traces in a web app.
- [Commands](https://github.com/natsuzora-dev/tazuna/blob/v0.9.0/docs/commands.md): flags and exit codes.
- [Guarantees](https://github.com/natsuzora-dev/tazuna/blob/v0.9.0/docs/guarantees.md): what each verdict claims.
