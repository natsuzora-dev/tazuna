// Plays the inputs of each trace in one directory to the program, and writes
// what the program did as a trace of the same name in another.
// Usage: node web/replay.mjs <from> <to>

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { createTodo } from "./todo.mjs";

const [from, to] = process.argv.slice(2);
mkdirSync(to, { recursive: true });

for (const file of readdirSync(from)) {
  const lines = readFileSync(join(from, file), "utf8").trim().split("\n");
  const trace = replay(lines.map((line) => JSON.parse(line)));
  writeFileSync(join(to, file), trace.map((line) => JSON.stringify(line) + "\n").join(""));
}

function replay([header, ...lines]) {
  const trace = [header];
  let now = 0;
  const todo = createTodo({ now: () => now, record: (line) => trace.push(line) });
  // For each id that the spec made, the one that the program made.
  const ids = new Map();
  const own = (id) => (id.made ? { made: ids.get(id.made) } : id);
  let lastAdded;
  for (const line of lines) {
    if (line.in === "clock") {
      trace.push(line);
      now += line.advance;
      todo.sendDueReminders();
    } else if (line.in === "command" && line.name === "add") {
      trace.push(line);
      lastAdded = todo.add(line.id, line.payload);
    } else if (line.in === "command" && line.name === "complete") {
      const task = own(line.payload);
      trace.push({ ...line, payload: task });
      todo.complete(line.id, task.made ?? task);
    } else if (line.in === "timer" && trace.some((each) => each.in === "timer" && each.key.made === own(line.key).made)) {
      // The program sent this reminder by itself when its time came.
    } else if (line.in) {
      throw new Error(`Not done: ${JSON.stringify(line)}`);
    } else if (line.value?.Added) {
      ids.set(line.value.Added.task.made, lastAdded);
    }
  }
  return trace;
}
