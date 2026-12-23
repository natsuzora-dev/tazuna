import Tazuna.Semantics.TysWithin

namespace Tazuna.Ir

variable {T : TypeTable}

theorem rootFuns_reach {O N : Type} {P : List (AnySite T)} {W : NodeRef → Prop} {v : ServiceIn T O N}
    (hr : v.Reach P W) : ∀ r ∈ rootFuns v, r.2.asSite ∈ P := by
  intro r hrm
  simp only [rootFuns, RuleV.anys, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil,
    or_false, or_assoc] at hrm
  rcases hrm with rfl | ⟨ru, hru, rfl⟩ | ⟨x, hx, ⟨ru, hru, rfl⟩ | rfl | ⟨ru, hru, rfl⟩⟩ | ⟨q, hq, ⟨ru, hru, rfl⟩ | rfl⟩ |
    ⟨x, hx, ⟨ru, hru, rfl⟩ | rfl | ⟨ru, hru, rfl⟩⟩ | ⟨q, hq, ⟨ru, hru, rfl⟩ | rfl⟩ |
    ⟨m, hm, rfl | rfl | ⟨t, ht, rfl⟩ | ⟨ru, hru, rfl⟩ | rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl | rfl | rfl⟩
  · exact hr.apply
  · exact (hr.invariants ru hru).holds
  · exact ((hr.commands x hx).validates ru hru).holds
  · exact (hr.commands x hx).decide
  · exact ((hr.commands x hx).ensures ru hru).holds
  · exact ((hr.queries q hq).validates ru hru).holds
  · exact (hr.queries q hq).resolve
  · exact ((hr.ownCommands x hx).validates ru hru).holds
  · exact (hr.ownCommands x hx).decide
  · exact ((hr.ownCommands x hx).ensures ru hru).holds
  · exact ((hr.ownQueries q hq).validates ru hru).holds
  · exact (hr.ownQueries q hq).resolve
  · exact (hr.machines m hm).instances
  · exact (hr.machines m hm).on
  · exact ((hr.machines m hm).timers t (Option.mem_toList.1 ht)).due
  · exact ((hr.machines m hm).invariants ru hru).holds
  · exact (hr.machines m hm).entry.site
  · exact (hr.reactions x hx).react.site
  · exact (hr.subscriptions x hx).wrap
  · exact (hr.deadlines x hx).after
  · exact (hr.deadlines x hx).then_
  · exact (hr.deadlines x hx).at_

end Tazuna.Ir
