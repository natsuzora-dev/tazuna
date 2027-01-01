// The program: a list of tasks in memory. It tells `record` each thing it does,
// as a line of a trace.

const hour = 3_600_000;

export function createTodo({ now, record }) {
  const tasks = new Set();
  const reminders = new Map();
  let added = 0;

  const answer = (ask, outcome) => record({ out: "response", to: ask, ...outcome });

  return {
    add(ask, title) {
      if (title === "") {
        answer(ask, { outcome: "invalid", cause: "requires", rules: ["title_is_not_empty"] });
        return;
      }
      added += 1;
      const task = `task-${added}`;
      const remindAt = now() + hour;
      tasks.add(task);
      reminders.set(task, { title, remindAt });
      answer(ask, { outcome: "accepted" });
      record({ out: "event", value: { Added: { task: { made: task }, title, remind_at: remindAt } } });
      return task;
    },

    complete(ask, task) {
      if (!tasks.has(task)) {
        answer(ask, { outcome: "refused", refusal: { NoSuchTask: {} } });
        return;
      }
      tasks.delete(task);
      reminders.delete(task);
      answer(ask, { outcome: "accepted" });
      record({ out: "event", value: { Completed: { task: { made: task } } } });
    },

    sendDueReminders() {
      for (const [task, { title, remindAt }] of reminders) {
        if (remindAt > now()) continue;
        reminders.delete(task);
        record({ in: "timer", name: "remind", key: { made: task } });
        record({ out: "event", value: { Reminded: { task: { made: task }, title } } });
        record({ out: "message", topic: "mails", value: { Mail: { subject: title } } });
      }
    },
  };
}
