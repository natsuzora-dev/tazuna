import { mkdirSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { createTodo } from "./todo.mjs";

const [from, to] = process.argv.slice(2);
mkdirSync(to, { recursive: true });

const made = (lines) =>
  lines.flatMap((line) =>
    line.out === "event" && line.value.tag === "Added"
      ? [line.value.task.fresh]
      : line.out === "request"
        ? [line.id]
        : [],
  );

// The spec and the implementation make the same things in the same order, each under its own names, so the n-th
// name the spec's trace made is the n-th the implementation's made.
const ownNames = (spec, own) => {
  const ownMade = made(own);
  return new Map(made(spec).flatMap((name, n) => (ownMade[n] === undefined ? [] : [[name, ownMade[n]]])));
};

const isFresh = (id) => typeof id === "object" && id !== null;

for (const file of readdirSync(from, { recursive: true }).filter((name) => name.endsWith(".jsonl"))) {
  const [header, ...lines] = readFileSync(join(from, file), "utf8").trim().split("\n").map((line) => JSON.parse(line));
  const trace = [header];
  const madeTasks = new Set();
  const wireTask = (task) => (madeTasks.has(task) ? { fresh: task } : task);
  const todo = createTodo((line) => {
    if (line.out !== "event") return trace.push(line);
    if (line.value.tag === "Added") madeTasks.add(line.value.task);
    trace.push({ ...line, value: { ...line.value, task: wireTask(line.value.task) } });
  });

  lines.forEach((line, index) => {
    const names = ownNames(lines.slice(0, index), trace);
    const ours = (name) => names.get(name) ?? name;
    const task = (id) => (isFresh(id) ? ours(id.fresh) : id);
    const wire = (id) => (isFresh(id) ? { fresh: task(id) } : id);
    switch (line.in) {
      case "request": {
        const byTask = line.name === "complete";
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
