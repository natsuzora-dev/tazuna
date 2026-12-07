import gleam/int
import gleam/list
import gleam/string

pub type Json {
  Str(String)
  Int(Int)
  Bool(Bool)
  Array(List(Json))
  Object(List(#(String, Json)))
}

/// The text of `j`, each object's keys in the order `j` lists them.
pub fn encode(j: Json) -> String {
  write(j, fn(fields) { fields })
}

/// The text Lean's printer writes for `j` (`Wire.print` in
/// lean/Tazuna/Wire.lean): each object's keys ascending. The engine refuses
/// an IR text that is not this text of the value it reads.
pub fn canonical(j: Json) -> String {
  write(j, list.sort(_, fn(a, b) { string.compare(a.0, b.0) }))
}

fn write(
  j: Json,
  order: fn(List(#(String, Json))) -> List(#(String, Json)),
) -> String {
  case j {
    Str(s) -> quote(s)
    Int(n) -> int.to_string(n)
    Bool(True) -> "true"
    Bool(False) -> "false"
    Array(items) ->
      "[" <> string.join(list.map(items, write(_, order)), ",") <> "]"
    Object(fields) ->
      "{"
      <> string.join(
        list.map(order(fields), fn(f) { quote(f.0) <> ":" <> write(f.1, order) }),
        ",",
      )
      <> "}"
  }
}

/// Lean's escapes (`escChar` in lean/Tazuna/Wire.lean), so a line the
/// launcher prints escapes as the engine's lines do.
fn quote(s: String) -> String {
  let body =
    string.to_utf_codepoints(s)
    |> list.map(fn(c) {
      case string.utf_codepoint_to_int(c) {
        0x22 -> "\\\""
        0x5C -> "\\\\"
        0x0A -> "\\n"
        0x0D -> "\\r"
        n if n < 0x20 ->
          "\\u" <> string.pad_start(string.lowercase(int.to_base16(n)), 4, "0")
        _ -> string.from_utf_codepoints([c])
      }
    })
  "\"" <> string.concat(body) <> "\""
}
