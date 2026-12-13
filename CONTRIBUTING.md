# Contributing

tazuna does not accept pull requests.
To report a bug or suggest an idea, open an issue.

## Run the samples with an engine you built

To run a sample with an engine built from this tree, build the engine with `lake build` in `lean/`, then run `scripts/z3`, which puts z3 beside it.
Set `TAZUNA_ENGINE` to the engine's path, `lean/.lake/build/bin/tazuna-engine`, and the launcher runs that engine instead of fetching one.
