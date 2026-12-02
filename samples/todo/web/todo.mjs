// The todo service as an implementation, with its own names for tasks and mails. `record` receives every output as a
// line of a tazuna trace.

const hour = 3_600_000;
const rejected = (tag) => ({ outcome: "rejected", rejection: { tag } });

export function createTodo(record) {
  const tasks = new Map();
  let now = 0;
  let taskCount = 0;
  let mailCount = 0;

  const out = (line) => record({ ...line, time: now });
  const answer = (to, outcome) => out({ out: "answer", to, ...outcome });
  const event = (value) => out({ out: "event", value });

  const remind = (task) => {
    const { title } = tasks.get(task);
    event({ tag: "Reminded", task, title });
    out({
      out: "request",
      external: "mailer",
      name: "send",
      id: `mail-${++mailCount}`,
      input: { tag: "Mail", subject: title },
    });
  };

  return {
    request({ id: to, name, input, time }) {
      now = time;
      switch (name) {
        case "add": {
          if (input === "") return answer(to, { outcome: "invalid", cause: "rules", rules: ["title is not empty"] });
          const task = `task-${++taskCount}`;
          tasks.set(task, { title: input, dueAt: now + hour });
          answer(to, { outcome: "accepted" });
          return event({ tag: "Added", task, title: input });
        }
        case "complete":
          if (!tasks.delete(input)) return answer(to, rejected("NoSuchTask"));
          answer(to, { outcome: "accepted" });
          return event({ tag: "Completed", task: input });
        case "open tasks":
          return answer(to, { outcome: "answered", output: tasks.size });
        default:
          // Reminders run only from the clock, so `remind` has no route, and no spec trace sends it from outside.
          throw new Error(`no route for ${name}`);
      }
    },

    // Time moves to `time`; where the clock names a task, that task's reminder runs if it is due, one reminder per
    // clock line, as a job runner takes one due job at a time.
    clock(time, task) {
      now = time;
      const state = tasks.get(task);
      if (state?.dueAt !== undefined && state.dueAt <= now) {
        state.dueAt = undefined;
        remind(task);
      }
    },

    // The spec writes no event for the mailer's answer.
    answer() {},
  };
}
