<p align="center"><img src="https://raw.githubusercontent.com/natsuzora-dev/tazuna/v0.7.0/docs/logo/logo.svg" alt="tazuna logo" width="128"></p>

# tazuna

tazuna checks a spec of a service against itself and against the service's implementation.
You write the spec in Gleam: the commands and queries a service takes, the events that change its records, its timers, and the invariants and deadlines it promises.
Lean 4 defines what a spec means, and the Z3 solver proves what holds.
The same spec is the test oracle for the implementation: `verify` compares the implementation's log with what the spec says.

```sh
gleam add tazuna
gleam run -m tazuna -- check my_spec
```

On its first run, the launcher fetches the engine and z3 for your platform from the GitHub release of this package's version, and on every run checks each file against the SHA-256 the package pins.

The documentation lives in the repository:

- [README](https://github.com/natsuzora-dev/tazuna/blob/v0.7.0/README.md): the commands, installing, and the samples.
- [Concepts](https://github.com/natsuzora-dev/tazuna/blob/v0.7.0/docs/concepts.md): what a spec is made of.
- [Guarantees](https://github.com/natsuzora-dev/tazuna/blob/v0.7.0/docs/guarantees.md): what each output line claims and what it rests on.
- [Traces](https://github.com/natsuzora-dev/tazuna/blob/v0.7.0/docs/traces.md): the log format `verify` reads.
