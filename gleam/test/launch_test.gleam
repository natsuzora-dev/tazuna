import convert_test.{convert_text, example}
import gleam/list
import gleam/string
import simplifile
import tazuna/internal/kind
import tazuna/internal/launch
import tazuna/internal/launcher_line

/// One line of each kind the launcher prints, built as the launcher builds
/// it, for scripts/check to read with the engine's check of a line
/// (`kinds --launcher`). A converter finding comes from converting the
/// kind's example.
pub fn each_launcher_kind_writes_a_line_test() {
  let lines =
    list.map(kind.all, fn(k) {
      launcher_line.text(case k {
        kind.Internal(i) -> launcher_line.internal(i, "a message")
        kind.Usage(u) -> launcher_line.usage(u, "a message")
        kind.System(s) -> launcher_line.system(s, "a message")
        kind.Build(b) -> launcher_line.build(b)
        kind.Restricted(r) -> {
          let assert Error([finding]) = convert_text(example(r).0)
          launch.finding_line(finding)
        }
      })
    })
  let assert Ok(Nil) =
    simplifile.write("build/launcher.jsonl", string.join(lines, "\n") <> "\n")
}
