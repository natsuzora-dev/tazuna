import Tazuna.Trace.Verify
import Tazuna.Semantics.StepExamples

/-! Event line names: a trace names an event's source by its name, and by its owner too where another source of the
service has that name. -/

namespace Tazuna.Trace.Examples

open Tazuna.Ir Tazuna.Ir.StepExamples

#guard svc.eventNames == ["moved"]
#guard ({ svc with subscriptions := svc.subscriptions ++ svc.subscriptions.map ({ · with source := some "other" }) } : ServiceV).eventNames ==
  ["peer.moved", "other.moved"]

end Tazuna.Trace.Examples
