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
  const record = (line) => trace.push(line);
  let now = 0;
  const todo = createTodo({ now: () => now, record });

  // The program has names of its own for the tasks that it makes.
  const ownNames = new Map();
  let lastAdded;

  for (const line of lines) {
    if (line.in === "clock") {
      record(line);
      now += line.advance;
      todo.sendDueReminders();
    } else if (line.in === "command" && line.name === "add") {
      record(line);
      lastAdded = todo.add(line.id, line.payload);
    } else if (line.in === "command" && line.name === "complete") {
      // An id that the service made is an object, any other id is a text.
      const { made } = line.payload;
      const task = made ? ownNames.get(made) : line.payload;
      record({ ...line, payload: made ? { made: task } : task });
      todo.complete(line.id, task);
    } else if (line.out === "event" && line.value.Added) {
      ownNames.set(line.value.Added.task.made, lastAdded);
    }
    // Nothing is done for a timer line: the program finds out by itself what is due.
  }
  return trace;
}
