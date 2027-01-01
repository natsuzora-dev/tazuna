| Line | Other keys | It says |
| --- | --- | --- |
| `"in":"clock"` | `advance`: a whole number, not below 0 | So many milliseconds go by. No other line moves time. |
| `"in":"command"` | `name`: a text, `id`: a text, `caller`: a value, `payload`: a value | A command is asked, by the name of its function. `id` names the ask, for its response. |
| `"in":"query"` | `name`: a text, `id`: a text, `caller`: a value, `payload`: a value | A query is asked. |
| `"in":"sent"` | `by`: a text, `ago`: a whole number, not below 0, or `null`, `messages`: an array, each item a message with `id`, `topic` and `value` | Another service or an external has sent these messages together, `ago` milliseconds before this line; `null` where that is not known. The service does not see them yet. |
| `"in":"arrival"` | `of`: a text | A message that a `sent` line named reaches the service. A second such line is a copy. |
| `"in":"timer"` | `name`: a text, `key`: a value | A timer fires at the row with this key. |
| `"out":"response"`, `"outcome":"accepted"` | `to`: a text | The command was done. |
| `"out":"response"`, `"outcome":"resolved"` | `to`: a text, `result`: a value | The answer to a query. |
| `"out":"response"`, `"outcome":"rejected"` | `to`: a text, `rejection`: a value | The command was refused, with the reason that the spec gives. |
| `"out":"response"`, `"outcome":"invalid"`, `"cause":"callers"` | `to`: a text | `allows` does not let this caller ask. |
| `"out":"response"`, `"outcome":"invalid"`, `"cause":"rules"` | `to`: a text, `rules`: an array, each item a text | These rules of `requires` do not hold of what was asked. |
| `"out":"event"` | `value`: a value | An event of the service's own. |
| `"out":"message"` | `topic`: a text, `value`: a value | The service sent this message. |
