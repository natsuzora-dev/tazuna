<p align="center"><img src="https://raw.githubusercontent.com/natsuzora-dev/tazuna/v0.7.0/docs/logo/logo.svg" alt="tazuna logo" width="128"></p>

# tazuna

tazuna checks a spec of a service against itself and against the service's implementation.
You write the spec in Gleam: the commands and queries the service takes, the events that change its data, its timers, and the invariants and deadlines it promises.
Lean 4 defines what a spec means, and the Z3 solver proves what holds.
The same spec is the test oracle for the implementation.
tazuna writes a test input for each kind of output a run of the spec reaches, and `verify` compares the implementation's log of those runs with the spec.

```sh
gleam add tazuna
gleam run -m tazuna -- check my_spec
```

On its first run, the launcher fetches the engine and z3 for your platform from the GitHub release of this package's version.

The doc comments of `tazuna` and its modules are the reference for the DSL.
The other documentation lives in the repository:

- [README](https://github.com/natsuzora-dev/tazuna/blob/v0.7.0/README.md): getting started and the workflow.
- [The todo sample](https://github.com/natsuzora-dev/tazuna/blob/v0.7.0/samples/todo/README.md): a tutorial that takes one small spec through every step.
- [The shop sample](https://github.com/natsuzora-dev/tazuna/blob/v0.7.0/samples/shop/README.md): how to read the lines a larger spec printed, and how to write a recorder for `verify`.
- [Concepts](https://github.com/natsuzora-dev/tazuna/blob/v0.7.0/docs/concepts.md): the model a spec describes and why its rules are what they are.
- [Guarantees](https://github.com/natsuzora-dev/tazuna/blob/v0.7.0/docs/guarantees.md): what each line claims, what it rests on, and what tazuna does not check.
- [Traces](https://github.com/natsuzora-dev/tazuna/blob/v0.7.0/docs/traces.md): the log format that `verify` reads.
