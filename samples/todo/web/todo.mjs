const hour = 3_600_000;
const rejected = (variant) => ({ outcome: "rejected", rejection: { [variant]: {} } });

export function createTodo(record) {
  const tasks = new Map();
  let now = 0;
  let taskCount = 0;
  let mailCount = 0;

  const respond = (to, outcome) => record({ out: "response", to, ...outcome });
  const event = (value) => record({ out: "event", value });

  const remind = (task) => {
    const { title } = tasks.get(task);
    event({ Reminded: { task, title } });
    record({
      out: "request",
      external: "mailer",
      name: "send",
      id: `mail-${++mailCount}`,
      payload: { Mail: { subject: title } },
    });
  };

  return {
    request({ id: to, name, payload }) {
      switch (name) {
        case "add": {
          if (payload === "") return respond(to, { outcome: "invalid", cause: "rules", rules: ["title_is_not_empty"] });
          const task = `task-${++taskCount}`;
          tasks.set(task, { title: payload, dueAt: now + hour });
          respond(to, { outcome: "accepted" });
          return event({ Added: { task, title: payload } });
        }
        case "complete":
          if (!tasks.delete(payload)) return respond(to, rejected("NoSuchTask"));
          respond(to, { outcome: "accepted" });
          return event({ Completed: { task: payload } });
        case "open_tasks":
          return respond(to, { outcome: "resolved", result: tasks.size });
        default:
          throw new Error(`no route for ${name}`);
      }
    },

    clock(advance) {
      now += advance;
    },

    timer(task) {
      const state = tasks.get(task);
      if (state?.dueAt !== undefined && state.dueAt <= now) {
        state.dueAt = undefined;
        remind(task);
      }
    },

    response() {},
  };
}
