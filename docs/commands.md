# Commands

This page says what each command does, what it takes, what it writes and how it ends.
[Guarantees](guarantees.md) says what a verdict claims.

## The commands and their flags

Run every command in the Gleam project of the spec, as `gleam run -m tazuna -- <command> ...`.
`<root>` is the name of the module that has `spec()`, which is `src/<root>.gleam`.

| Command | What it does |
| --- | --- |
| `check <root>` | Checks that the spec and its models follow the rules of the language. |
| `verify <root> <traces-dir>` | Compares every `.jsonl` file below the directory with the spec. |
| `prove <root> --model <name> [--only <prefix>] [--jobs <n>]` | Shows which targets no run reaches. |
| `explore <root> --model <name> [--only <prefix>] [--jobs <n>]` | Looks for runs that reach targets. |
| `generate <root> --model <name> [--seed <n>]` | Writes long runs as test inputs. |
| `explain [<kind>]` | Says what a kind of line means and what to do next. Without a kind, it says so for every kind. |

Every command but `explain` first runs `gleam build` and `check`, and stops at a finding.
`explore` runs `prove` first.
`generate` runs only `check` before its own work.

### `--model` picks the model

`--model <name>` names the function of the root module that returns the model.
There is no default, even with one model.
`check` takes no `--model`, because it checks every model of the root module.
`verify` takes none, because the bounds do not concern it.

### `--only` picks targets

`--only <prefix>` judges only the targets whose `id` starts with the prefix.
It changes nothing in their lines, but `turns` of `Explore.tried` counts only what was done for them.
With `explore`, the files of other targets stay.
Run once without it before you rely on the whole.

### `--jobs` and `--seed`

`--jobs <n>` says how many questions go to z3 at once, and how many workers `explore` uses.
The default is 4, and no verdict depends on it.

`--seed <n>` gives other runs for another number.
The default is 1.

A flag that a command does not take ends in `Usage.arguments`, which names it.
A flag given twice ends in `Usage.arguments` too, which does not name it.

## What prove does

For each target, `prove` asks z3 one question for each group of steps.
A group is the steps of one of these:

- a command
- a response to one kind of request
- an event topic
- a clock line
- a timer of a machine

Each question asks for a state in which every invariant holds, and an input whose step breaks the property or shows the output kind.

`prove` first sends a short version of the question, with only the facts that speak of the values that the target reads.
If z3 finds no counterexample there, there is none.
If it finds one, `prove` checks it against the full question.
When it does not fit, `prove` asks again with more facts, and at last sends the full question itself.
This is why most questions are small.

Every question has the same resource limit of 50,000,000, on every machine.
A question that reaches it gets no answer, and a target that needs the answer is left `Target.undecided`.

## What explore does

`explore` looks for a run for each target that `prove` did not settle for runs of any length.
It runs the spec from the start on inputs that it picks.

It keeps a state that holds something that no kept state held at the same place.
A place is a field of the data, of a machine's state or of a waiting request, such as the status of an order.
What is new can be an order in a new phase, another number, text or date, a time at another distance from now, or one more item.
It goes on from kept states for a few inputs at a time.
Most often it picks states from the places that it went on from least, and it takes the kinds of input and the outcomes that it saw least.
So it gets far without trying every run, which would take time that doubles again and again with length.

### When explore stops

For each service, `explore` stops once every target has a run.
It also stops after 8,000 steps in a row that showed no output kind, broken property or late deadline for the first time.
Such a step is one turn of a run, for which `explore` tries several inputs.
It never stops by the clock.
It makes each run that it found shorter, though not always the shortest.

### Runs from the last time

Before it looks, `explore` runs the files that the last run left in `examples/generated/`.
A file stays as it is if it still shows its target, and every input and every state before the last step is within the bounds.
So an edit elsewhere does not lose a run, and a repository that holds the directory has the same run in CI.
A file that does not read, or no longer shows its target, counts as none.

### Where inputs take their values

Values come from the state, from the service's code and from the model's `values`.
[`scope`](https://hexdocs.pm/tazuna/tazuna.html#scope) on HexDocs describes them.

`explore` goes on from no state past the bounds.
It also goes on from none with a number past 2^53 or a text above 10,000 characters, unless the service or the model writes one as large.
Without this, a service that squares a number would make numbers without end.

## What generate does

`generate` writes 50 runs of each service, 40 inputs each.
Each input is one that `explore` would try there.
Each time, it takes the kind of input that came least after the one before, so many kinds come right after many others.

A run takes only what is possible at that moment: a timer must be due, and a response needs a waiting request.
So a pair that needs a rare state may be in no run.

Its line tells what the runs hold:

| Field | What it lists |
| --- | --- |
| `taken` | What the files hold. |
| `left` | What was tried and stands in no run. |
| `kindsNotTaken` | The kinds of input that no run has. |

A pair in neither `taken` nor `left` never came up, and no line names it.

## Exit codes and lines

Each kind of line has one exit code, and a run exits with the code of its worst line.
From worst to best, the order is `internal`, `cannotRun`, `failure`, `undecided`, `ok`.

<!-- gen-dsl: exit codes -->
| Code | Meaning |
| --- | --- |
| 0 | ok: every line is a success. |
| 1 | failure: a line is a failure. |
| 2 | undecided: a line is not settled and none is a failure. |
| 3 | cannotRun: the command could not run as asked, or it had nothing to judge. The spec is not judged. |
| 4 | internal: tazuna has a bug. A spec that reaches it has found one: report it. |
<!-- gen-dsl: end -->

A line is about one thing, its `unit`, which `explain <kind>` gives.
Lines about one kind of thing have the same fields that name it.

<!-- gen-dsl: line units -->
| `unit` | A line is about | Kinds |
| --- | --- | --- |
| `run` | the run as a whole, which no field names | `Internal.error`, `Usage.arguments`, `System.error`, `Build.failed` |
| `specPlace` | a place in the spec: a module's `file`, `line` and `col` | `Restricted.unreadSyntax`, `Restricted.float`, `Restricted.highCodePoint`, `Restricted.bitArray`, `Restricted.panic`, `Restricted.todo`, `Restricted.echo`, `Restricted.letAssert`, `Restricted.assert`, `Restricted.listSpread`, `Restricted.listPattern`, `Restricted.stringPrefixPattern`, `Restricted.external`, `Restricted.foreignFunction`, `Restricted.foreignType`, `Restricted.recursion`, `Restricted.recursiveType`, `Restricted.incomparable`, `Restricted.keptCapture`, `Restricted.keepingBuiltinValue`, `Restricted.structureValue`, `Restricted.functionChoice`, `Restricted.unqualifiedImport`, `Restricted.multiVariantUpdate`, `Restricted.variantField`, `Restricted.annotationNeeded`, `Restricted.typeAlias`, `Illegal.duplicateName`, `Illegal.caseName`, `Illegal.nameCharacters`, `Illegal.nameNotLiteral`, `Illegal.notFunctionBody`, `Illegal.duplicateDeclaration`, `Illegal.unknownTopic`, `Illegal.unknownHandle`, `Illegal.notPlain`, `Illegal.tableKey`, `Illegal.machineKey`, `Illegal.rejectionType`, `Illegal.initialInstances`, `Illegal.initialInvariant`, `Illegal.pastBounds`, `Illegal.minimum`, `Illegal.scopePerService`, `Illegal.notInService`, `Illegal.duplicateBound`, `Illegal.boundField` |
| `service` | one service, `service` | `Check.passed`, `Explore.tried`, `Generate.written` |
| `target` | one target of a service, `service` and `target` | `Target.holds`, `Target.violated`, `Target.undecided`, `Target.unreachable`, `Target.reached`, `Target.notFound` |
| `traceFile` | one trace file, `trace` | `Verify.passed`, `Verify.differs`, `Verify.fault`, `Verify.malformed`, `Verify.undecided` |
| `kind` | one kind of line, `explained` | `Explain.kind` |
<!-- gen-dsl: end -->

## What decides a line, and what does not

| Command | What its lines depend on |
| --- | --- |
| `prove` | The spec, the model, the engine and the version of z3. |
| `explore` | The same, and the files in `examples/generated/`. |
| `generate` | The spec, the model, `--seed` and the engine. It starts no z3. |

For lines of `explore` that depend on nothing earlier, delete `examples/generated/` first.

No verdict depends on `--jobs`, on how fast the machine is, or on the cache.
Whether a run gives verdicts at all can depend on them: a question that takes z3 ten minutes ends the run in `System.error`, and that depends on the machine and `--jobs`.
A line about a service depends on that service, the externals it calls and its scope, not on other services.
It names a type with its module, so moving a type can change a line.

### No flag limits the time

If a flag limited the time, which targets end in time would depend on the machine.
When a question runs into the ten minutes, fewer `--jobs` or smaller bounds help.

`generate` has no limit of time either.
A spec whose numbers grow very large with each input can keep it busy for long.

## Each run checks the engine and z3

The first run fetches the engine and z3 for your platform from the GitHub release of the package's version, into the user cache directory.
The engine runs only the z3 beside it.
These checks follow:

| What is checked | By whom | When | Against what |
| --- | --- | --- | --- |
| The engine's SHA-256 | The launcher | Every run | The value in the package. |
| The version that the engine prints | The launcher | Every run | The package's version. |
| z3's SHA-256 | The engine | Every `prove` and `explore` | The official build of the Z3 release that the engine was checked with, one for each platform. |

If a fetch or a check fails, or z3 is missing, the run ends in `System.error` and judges nothing.

`TAZUNA_ENGINE` set to a path makes the launcher run that engine and skip the check of its SHA-256.
The launcher and the engine must belong to one release, because the engine reads only what the launcher of that release wrote for that run.

## tazuna writes only its write targets

tazuna makes, changes and deletes files only in these four places:

| Place | Who writes there | What happens |
| --- | --- | --- |
| `examples/generated/` of the project | `explore` | Without `--only`, it replaces everything there, your own files too. It removes a symbolic link there, but not what the link points to. With `--only`, it writes or deletes only the file of each target that it judges, and stops with `System.error` at a symbolic link. |
| `examples/generated_runs/` | `generate` | It replaces everything there, your own files too. It removes a symbolic link there, but not what the link points to. |
| `build/tazuna/` | A run | It holds what the launcher hands to the engine, the answers of z3 in `prove-cache/`, each script for z3 in `scripts/`, deleted once answered, and new files for `examples/` in `staged/` until they are complete. |
| `tazuna/` in the user cache directory | A run | It holds the engine and z3 that were fetched, in `<version>/<platform>/`. |

The user cache directory is `~/Library/Caches` on macOS and `%LOCALAPPDATA%` on Windows.
Elsewhere it is `$XDG_CACHE_HOME`, or `~/.cache` where that is unset or empty.

Of the programs that tazuna starts, `gleam build` writes `build/` as always, and z3 writes no file.

### The cache of z3's answers

The cache keeps z3's answer to each script under the SHA-256 of the script, apart for each build of z3.
So after an edit, `prove` asks z3 only the scripts that changed.
Moving code or editing a comment changes none.

An answer `unknown` is kept only where z3 stopped at its resource limit, or at a theory that it does not decide completely.
An unreadable file counts as missing.
You may keep the cache over releases, and delete it at any time.

### What a stopped run leaves

`explore` and `generate` change the directories in `examples/` only when every run is made.
`generate`, and `explore` without `--only`, write to `build/tazuna/staged/` and then rename the directory into place.
So a run that is stopped, even killed, leaves the old directory or the complete new one.
In the moment between two renames there may be none, and the old files are then in `staged/`.
What is left in `staged/` stays until you delete it or run `gleam clean`.
`explore --only` writes each file whole, one target after another.

In these cases files are written in place, and a run killed at that moment can leave only some of them:

- The directory is a symbolic link or a mount.
- `build/` is on another file system than `examples/`.
- On Windows, another program has the directory or a file in it open, or the path in `staged/` is too long.

### Stopping a run

These end the launcher, the engine and every z3: Ctrl-C twice, a closed terminal, or a SIGTERM to Erlang.
`gleam run` itself ignores a SIGTERM sent to it alone.
After Ctrl-C twice the exit code is 0, as Erlang and Gleam set it.
So read a run without its lines as no result.

If only the engine is killed, the launcher ends the rest and prints `Internal.error`.
On Windows, or if the launcher is killed too, a z3 may go on for up to eleven minutes.

### Links and paths

If one of the four places is itself a symbolic link, tazuna follows it, as `gleam build` does for `build/`, because you made the link.
Below the four places it follows no link, and stops with `System.error` where it would have to.

A file name made from the spec's names may have at most 255 bytes of UTF-8.
A whole path may have at most this length:

| System | Most |
| --- | --- |
| Windows | 259 UTF-16 units |
| macOS | 1,023 bytes |
| Elsewhere | 4,095 bytes |

A longer one ends in `System.error` before any directory is made.
