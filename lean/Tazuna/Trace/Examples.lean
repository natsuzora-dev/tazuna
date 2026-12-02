import Tazuna.Trace.Verify
import Tazuna.Semantics.StepExamples

/-! The trace writer and verify agree: a trace written from inputs (`traceOf`, what explore and search write), printed as text
and read back as verify reads a file, replays as passed. -/

namespace Tazuna.Trace.Examples

open Tazuna.Ir Tazuna.Ir.StepExamples

/-- Whether the trace of the inputs, printed and parsed again, replays as passed. -/
def replays (xs : List (Input svc)) : Bool :=
  match traceOf prelude svc xs with
  | .ok tr =>
    let text (w : Wire) := (Wire.parse w.text).toOption
    let read := tr.numbered.mapM fun (k, l) => (text l.toWire >>= (Line.ofWire · |>.toOption)).map (k, ·)
    match (text (header tr.service) >>= headerService?), read with
    | some "sum", some lines => match replayAt prelude svc lines with
      | .passed => true
      | _ => false
    | _, _ => false
  | .error _ => false

-- Commands (accepted, invalid, rejected), a query, an event, which sets the machine's timer, a clock line to the
-- deadline, one that names the timer, firing it and sending `ping`, and the answer to it.
#guard replays [cmd 1 5, cmd 2 5, cmd 1 0, .query ⟨0, by decide⟩ (1 : Int) (0 : Int), .event ⟨0, by decide⟩ (2 : Int),
  wait 10, ring 10, .answer 0 ⟨Ty.result .int .str, .inl ((0 : Int), ())⟩]
-- An event line names its source by its name, and by its owner too where another source of the service has that name.
#guard svc.eventNames == ["moved"]
#guard ({ svc with subscribes := svc.subscribes ++ svc.subscribes.map ({ · with source := some "other" }) } : ServiceV).eventNames ==
  ["peer.moved", "other.moved"]
-- A trace stops where the spec faults, after the faulting step's in line: explore and search write such a trace only for a run
-- that breaks one of prove's targets.
#guard match traceOf prelude svc [cmd 1 60] with
  | .error (.fault 1 _ [_]) => true
  | _ => false

end Tazuna.Trace.Examples
