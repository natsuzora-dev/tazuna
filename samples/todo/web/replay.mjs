import { mkdirSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { createTodo } from "./todo.mjs";

const [from, to] = process.argv.slice(2);
mkdirSync(to, { recursive: true });

const made = (lines) =>
  lines.flatMap((line) =>
    line.out === "event" && "Added" in line.value
      ? [line.value.Added.task.fresh]
      : line.out === "request"
        ? [line.id]
        : [],
  );

// The spec and the implementation make the same things in the same order, each under its own names, so the n-th
// name the spec's trace made is the n-th the implementation's made. A name the implementation has not made, as when a
// broken one skips a reminder, stays the spec's: the replay goes on, and verify reports the difference.
const ownNames = (spec, own) => {
  const ownMade = made(own);
  const names = new Map(made(spec).flatMap((name, n) => (ownMade[n] === undefined ? [] : [[name, ownMade[n]]])));
  return (specName) => names.get(specName) ?? specName;
};

const isFresh = (id) => typeof id === "object" && id !== null;

for (const file of readdirSync(from, { recursive: true }).filter((name) => name.endsWith(".jsonl"))) {
  const [header, ...lines] = readFileSync(join(from, file), "utf8").trim().split("\n").map((line) => JSON.parse(line));
  const trace = [header];
  const madeTasks = new Set();
  const traceId = (ownTask) => (madeTasks.has(ownTask) ? { fresh: ownTask } : ownTask);
  const todo = createTodo((line) => {
    if (line.out !== "event") return trace.push(line);
    const [[variant, fields]] = Object.entries(line.value);
    if (variant === "Added") madeTasks.add(fields.task);
    trace.push({ ...line, value: { [variant]: { ...fields, task: traceId(fields.task) } } });
  });

  lines.forEach((line, index) => {
    const ownName = ownNames(lines.slice(0, index), trace);
    const ownTask = (specId) => (isFresh(specId) ? ownName(specId.fresh) : specId);
    const ownTraceId = (specId) => (isFresh(specId) ? { fresh: ownTask(specId) } : specId);
    switch (line.in) {
      case "request": {
        const byTask = line.name === "complete";
        trace.push(byTask ? { ...line, payload: ownTraceId(line.payload) } : line);
        todo.request(byTask ? { ...line, payload: ownTask(line.payload) } : line);
        break;
      }
      case "response": {
        const response = { ...line, to: ownName(line.to) };
        trace.push(response);
        todo.response(response);
        break;
      }
      case "clock": {
        trace.push(line);
        todo.clock(line.advance);
        break;
      }
      case "timer": {
        trace.push({ ...line, key: ownTraceId(line.key) });
        todo.timer(ownTask(line.key));
        break;
      }
    }
  });

  mkdirSync(dirname(join(to, file)), { recursive: true });
  writeFileSync(join(to, file), trace.map((line) => JSON.stringify(line)).join("\n") + "\n");
}
