<p align="center"><img src="https://raw.githubusercontent.com/natsuzora-dev/tazuna/v0.10.0/docs/logo/logo.svg" alt="tazuna logo" width="128"></p>

# tazuna

tazuna checks the design of your services, and then whether your program follows it.
You write the design in Gleam, with what must always be true, what a service promises and what must be done in time.
This is the spec.

**Do my rules always hold?**
`prove` answers for each rule: it holds, it holds as long as some other rules do, or `prove` could not decide.
`holds` is for runs of any length, with any amount of data.
It holds as long as externals keep their promises, and messages and timers come no later than the spec says.

**If not, how does it break?**
`explore` looks for a run that breaks the rule, but it does not try every run.

**Does my program do what the spec says?**
Your program writes a log of what it did, called a trace, and `verify` compares it with the spec.
Your program can be in any language that can write a trace.

## Add it to a project

```sh
gleam add tazuna
```

The [README](https://github.com/natsuzora-dev/tazuna/blob/v0.10.0/README.md) writes a first spec and checks it.
The first command fetches tazuna's engine, which does the checks, and z3 for your platform from the GitHub release of this version.

## Use it with a coding agent

A spec project holds a skill for coding agents at `build/packages/tazuna/priv/skills/tazuna/SKILL.md`.
Copy it to your agent's skills directory.

## Where to read on

- [Todo tutorial](https://github.com/natsuzora-dev/tazuna/blob/v0.10.0/samples/todo/README.md): one small spec, step by step.
- [Concepts](https://github.com/natsuzora-dev/tazuna/blob/v0.10.0/docs/concepts.md): read it before your own spec.
- [HexDocs](https://hexdocs.pm/tazuna/tazuna.html): what each function takes.
- [Shop sample](https://github.com/natsuzora-dev/tazuna/blob/v0.10.0/samples/shop/README.md): several services.
- [Commands](https://github.com/natsuzora-dev/tazuna/blob/v0.10.0/docs/commands.md): flags, files and exit codes.
- [Traces](https://github.com/natsuzora-dev/tazuna/blob/v0.10.0/docs/traces.md): what your program must record.
- [Guarantees](https://github.com/natsuzora-dev/tazuna/blob/v0.10.0/docs/guarantees.md): what each verdict claims.
