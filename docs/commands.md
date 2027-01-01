# Commands

This page is for whoever runs tazuna or sets it up in CI: the flags, the exit codes, the files, and what a stopped command leaves.
[Guarantees](guarantees.md) says what a line claims.

## Running a command

Run each command in the Gleam project of your spec:

```sh
gleam run -m tazuna -- prove todo_spec
```

`todo_spec` is the `<root>`: the module with the function `spec`, without `src/` and `.gleam`.
[The list of commands](tables/commands.md) shows what each one takes.

| Command | What it does |
| --- | --- |
| `check` | Says whether tazuna can read the spec and its models. |
| `prove` | Looks for a proof of each rule. |
| `explore` | Runs `prove`, then looks for runs, also runs that break a rule. |
| `generate` | Writes 50 long runs of each service, as inputs for your tests. |
| `verify` | Compares every `.jsonl` file below a directory with the spec. |
| `explain` | Says what a kind of line means and what to do next. |

Each command but `explain` first runs `gleam build` and then `check`, and stops if either finds something.

Each line that tazuna prints is one JSON object with a `kind`, on the standard output.
What `gleam build` says goes to the standard error output.
[Every kind is listed](tables/kinds.md), and `explain <kind>` says the same about one.

## Flags

| Flag | Of | What it does |
| --- | --- | --- |
| `--model <name>` | `explore`, `generate` | Names the function of the root module that returns the model. It must be given. |
| `--only <name>` | `explore` | Looks only at one rule, or one thing that can happen. The whole name, or its first parts up to a dot, such as `todo.always`. |
| `--jobs <number>` | `prove`, `explore` | How many z3 run at once. Without it, 4. No line depends on it. |
| `--seed <number>` | `generate` | Another number gives other runs. Without it, 1. |

A command with a flag given twice, or one that it does not take, ends in `Usage.arguments`.

## Exit codes

A command ends with the code of its worst line.

| Code | Meaning |
| --- | --- |
| 0 | Every line is fine. |
| 2 | Something is not settled, and nothing failed. |
| 1 | Something failed, such as a broken rule or a trace that differs. |
| 3 | The command could not run as asked. |
| 4 | tazuna has a bug. Please report it. |

The table goes from best to worst.
In CI, take each code but 0 as a failed step, or let 2 pass if you accept rules that are not settled.

## The files that `explore` and `generate` write

| Directory | Who writes it | What the command does with it |
| --- | --- | --- |
| `examples/generated/` | `explore` | Replaces everything in it. With `--only`, it writes or deletes only the files of what it looks at. |
| `examples/generated_runs/` | `generate` | Replaces everything in it. |

Both directories belong to tazuna, so put your own files elsewhere: they are deleted there.

## What is kept between runs

| What | Where | May you delete it? |
| --- | --- | --- |
| The answers of z3 | `build/tazuna/prove-cache/` in the project | Yes. The next `prove` asks again. |
| The runs that `explore` found | `examples/generated/` | Yes. The next `explore` searches from nothing, and may not find a run that it had. |
| The engine and z3 | `tazuna/<version>/<platform>/` in the user cache directory | Yes. The next command fetches them again. |

The user cache directory is `~/Library/Caches` on macOS and `%LOCALAPPDATA%` on Windows.
Elsewhere it is `$XDG_CACHE_HOME`, or `~/.cache` where that is not set.
While a command runs, `build/tazuna/` also holds a `.json` file of its own with the spec, which the launcher, the part of tazuna that is written in Gleam, hands to the engine.
A command that is killed may leave it there, and you may delete it.

With the kept answers, `prove` asks z3 only what an edit changed.
A new comment, a moved function or a new variable name changes no question.
An answer that another version of tazuna kept is not used.

`explore` first tries the run that it kept for each thing, and keeps it if it still shows the same.
If you commit `examples/generated/`, your CI starts from the same runs as you.

In CI, each run may start on an empty machine.
To keep the answers, the engine and z3 from one run to the next, save their two directories.
On GitHub Actions with Linux:

```yaml
- uses: actions/cache@v6
  with:
    path: |
      build/tazuna/prove-cache
      ~/.cache/tazuna
    key: tazuna-${{ runner.os }}-${{ github.run_id }}
    restore-keys: tazuna-${{ runner.os }}-
- run: gleam run -m tazuna -- prove todo_spec
```

GitHub does not overwrite a saved cache, so each run saves one under a new `key`.
`restore-keys` brings back the newest one.

## What the lines depend on

| Command | Its lines depend on |
| --- | --- |
| `check` | The spec. |
| `prove` | The spec and the engine with its z3. |
| `explore` | The same, the model, and the files in `examples/generated/`. |
| `generate` | The spec, the model, `--seed` and the engine. It starts no z3. |
| `verify` | The spec, the traces and the engine. |

They do not depend on the machine, on `--jobs`, on the order of the parts of a spec, or on the kept answers.
One thing can differ between machines: if z3 takes ten minutes for one question, the command ends in `System.error`.

`prove`, `explore` and `generate` judge or run one service at a time.
They do not run the code of the other services: they take from them only their topics, promises and deadlines.
So a change to the code of one service leaves the runs of the others as they were.
The line about a rule may still change, when it rests on a promise of another service that is no longer proved.

## How long a command takes

No flag limits the time, since what ends in time would then depend on the machine.
z3 has a limit on each question that counts its work, not its time.
`explore` stops when it has a run of each thing it looks for, or after a long stretch that found nothing more.

## What a stopped command leaves

| Command | What is left |
| --- | --- |
| `prove` | The answers that z3 gave so far are kept, so the next run does not ask them again. |
| `explore`, `generate` | Each of the two directories is as it was before, or complete and new. In the short moment between two renames it may be missing, and the old files are then in `build/tazuna/staged/`. |

`explore --only` writes each file whole, one after the other.
Files are written in place, and a command that is killed can leave only some of them, when:

- the directory is a symbolic link or a mount,
- `build/` is on another file system than `examples/`,
- on Windows, another program holds the directory or a file in it open, or the path in `staged/` is too long.

To stop a run in a terminal, press Ctrl-C twice: after the first, Erlang shows a menu.
The engine and z3 stop with it.
The exit code is then 0, so take a command that printed no lines as no result.
A script must send its signal to the whole process group: a SIGTERM sent to `gleam` alone does not stop the command.

If the engine is killed, the command ends in `Internal.error`.
If z3 is killed, it ends in `System.error`.

## How the engine and z3 are checked

The first command fetches the engine and z3 for your platform from the GitHub release of the package's version.
The engine runs only the z3 that stands beside it.

| What is checked | Who checks | When | Against what |
| --- | --- | --- | --- |
| The engine's SHA-256 | the launcher | every command | the value in the package |
| The version that the engine prints | the launcher | every command | the package's version |
| z3's SHA-256 | the engine | every time it starts z3 | the official build of the same z3 version |

If a fetch or a check fails, the command ends in `System.error`, and its `message` says what to do.

`TAZUNA_ENGINE=<path>` runs that engine, with the z3 beside it, and fetches nothing.
Its SHA-256 is not checked, but its version must be the package's.

## Where tazuna writes

tazuna creates, changes and deletes files only in `examples/generated/`, `examples/generated_runs/`, `build/tazuna/` and its directory in the user cache.
`gleam build` writes `build/` as it always does.

If one of these four is itself a symbolic link, tazuna follows it.
Below them it follows no link.

A file name made from names of your spec may have at most 255 bytes of UTF-8.
A whole path may have at most 259 UTF-16 units on Windows, 1,023 bytes on macOS and 4,095 bytes elsewhere.
A longer one ends the command in `System.error`.
