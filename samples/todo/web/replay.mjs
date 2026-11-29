// Feeds the in lines of each trace under a directory (search's inputs or a scenario's snapshot) to the implementation
// and writes the implementation's own trace of the run to another directory, for `verify`.
// Usage: node replay.mjs <traces to replay> <directory to write>

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { createTodo } from "./todo.mjs";

const [from, to] = process.argv.slice(2);
mkdirSync(to, { recursive: true });

// The names a run made, in order: task ids and mail request ids. A trace writes an id the service made as
// `{"fresh": name}` and an id from outside as its name; the implementation only ever sees names.
const made = (lines) =>
  lines.flatMap((line) =>
    line.out === "event" && line.value.tag === "Added"
      ? [line.value.task.fresh]
      : line.out === "request"
        ? [line.id]
        : [],
  );
const isFresh = (id) => typeof id === "object" && id !== null;
// Every event the implementation writes names a task it made.
const tagged = (line) =>
  line.out === "event" ? { ...line, value: { ...line.value, task: { fresh: line.value.task } } } : line;

for (const file of readdirSync(from, { recursive: true }).filter((name) => name.endsWith(".jsonl"))) {
  const [header, ...lines] = readFileSync(join(from, file), "utf8").trim().split("\n").map((line) => JSON.parse(line));
  const trace = [header];
  const todo = createTodo((line) => trace.push(tagged(line)));

  lines.forEach((line, index) => {
    // An in line names what the spec made by the spec's names (id1, r1). The implementation made the same things in
    // the same order under its own names (task-1, mail-1), so the n-th name of one is the n-th of the other.
    const spec = made(lines.slice(0, index));
    const own = made(trace);
    const ours = (name) => own[spec.indexOf(name)] ?? name;
    // A task id as the implementation knows it, and as its own trace writes it.
    const task = (id) => (isFresh(id) ? ours(id.fresh) : id);
    const wire = (id) => (isFresh(id) ? { fresh: task(id) } : id);
    switch (line.in) {
      case "request": {
        const byTask = line.name === "complete" || line.name === "remind";
        trace.push(byTask ? { ...line, input: wire(line.input) } : line);
        todo.request(byTask ? { ...line, input: task(line.input) } : line);
        break;
      }
      case "answer": {
        const answer = { ...line, to: ours(line.to) };
        trace.push(answer);
        todo.answer(answer);
        break;
      }
      case "clock": {
        trace.push(line.machine === undefined ? line : { ...line, key: wire(line.key) });
        todo.clock(line.time, line.machine === undefined ? undefined : task(line.key));
        break;
      }
    }
  });

  mkdirSync(dirname(join(to, file)), { recursive: true });
  writeFileSync(join(to, file), trace.map((line) => JSON.stringify(line)).join("\n") + "\n");
}
