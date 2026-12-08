import convert_test.{convert_text, example}
import gleam/list
import gleam/string
import simplifile
import tazuna/internal/kind
import tazuna/internal/launch

/// One line of each kind the launcher prints, built as the launcher builds
/// it, for scripts/check to read with the engine's check of a line
/// (`kinds --launcher`). A converter finding comes from converting the
/// kind's example.
pub fn each_launcher_kind_writes_a_line_test() {
  let lines =
    list.map(kind.all, fn(k) {
      case k {
        kind.Internal(kind.Convert)
        | kind.Internal(kind.Engine)
        | kind.Usage(kind.Arguments)
        | kind.Usage(kind.System) -> launch.stop_line(k, "a message")
        kind.Build(kind.Failed) -> launch.build_failed_line()
        kind.Restricted(r) -> {
          let assert Error([finding]) = convert_text(example(r).0)
          launch.finding_line(finding)
        }
      }
    })
  let assert Ok(Nil) =
    simplifile.write("build/launcher.jsonl", string.join(lines, "\n") <> "\n")
}
