import Tazuna.Smt.DecodeTotal
import Tazuna.Smt.UnrollSorts
import Tazuna.Smt.Cover

/-! What an unrolled run means. Where a step's terms say what its result is (`StepOut.Rel`, `step_encode`), the state its
`StepOut.after` reads off the terms holds its condition exactly when the step takes place, and then denotes the result's
state (`after_rel`). The
denotation is `StateRel`, with the pending requests as a multiset, so the next step's theorems start from the run's own
state: no decoding between steps and no step congruence is needed. The initial state's constants denote the initial
state (`init_rel`). search does not rest on decoding a model: it replays the decoded run in Lean (`reach_trace`). -/

namespace Tazuna.Smt

open Tazuna.Ir


section
variable {M : Model} {L : Layout} {v : ServiceV}

theorem sorted_of_srt (hL : SortedLayout L) {t : Ty} (hs : (L.srt? t).isSome = true) : t.sorted = true := by
  unfold Layout.srt? at hs
  split at hs
  · rfl
  · rfl
  · rfl
  · simp [Ty.sorted]
  · rfl
  · rfl
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (by simpa using hs)
    exact sorted_of_find hL hx

/-- A data type that has a sort is comparable. -/
theorem comparable_of_srt (hL : SortedLayout L) {t : Ty} (hs : (L.srt? t).isSome = true) (hd : t.isData = true) :
    t.comparable = true :=
  Ty.comparable_of_sorted t (sorted_of_srt hL hs) hd

theorem relV_up_down {t : Ty} (h h' : t.isData = true) {x : t.den} {w : Val} (hx : RelV L t x w) :
    RelV L t (Ty.up t h' (Ty.down t h x)) w := by
  have e : Ty.up t h' (Ty.down t h x) = x := Ty.up_down t h x
  rw [e]; exact hx

/-- A decoded value whose names term holds has its names below the counter, under every renaming that keeps them. -/
theorem names_valid (hL : SortedLayout L) {fresh : TTerm .int} {N : Nat} (hn : fresh.denote M = .int (Int.ofNat N)) {t : Ty}
    (hs : (L.srt? t).isSome = true) (hd : t.isData = true) {x : TTerm (L.sort t)} {c : TTerm .bool} (h : namesT L fresh t x = some c)
    (hc : Holds M c) {y : t.den} (hy : decodeV L t (x.denote M) = some y) :
    ∀ P : PartialBijection, P.Fixes N → Ty.rel0 P t (Ty.down t hd y) (Ty.down t hd y) := fun _ hP =>
  have hcomp := comparable_of_srt hL hs hd
  Ty.self_of_below hP t hcomp ((names_rel0 hn hcomp h (relV_up_down hd _ (decode_rel t _ y hy))).1 hc)

/-- A decoded value whose `knownT` holds carries only ids from outside or among `seen`. -/
theorem known_ids {shown : List (TTerm .bool × TTerm (L.sort .id))} {seen : List IdV} (hs : IdsExact M L shown seen) (T : List TypeDecl)
    {t : Ty} (hd : t.isData = true) {x : TTerm (L.sort t)} (hk : Holds M (knownT L shown t x)) {y : t.den}
    (hy : decodeV L t (x.denote M) = some y) : ∀ i ∈ Ir.idsOf T t (Ty.down t hd y), i.Known seen := fun i hi =>
  (knownT_iff hs (decode_rel t _ y hy)).1 hk i ((idsOf_down T hd y i).1 hi)

/-- A decoded input whose names and `knownT` terms hold is one `Input.Shown` allows: valid, carrying only ids from
outside or shown. An answer to no request is no such input, since it is refused. -/
theorem input_shown (hL : SortedLayout L) (T : List TypeDecl) {hc : v.caller.isData = true} {n : Nat}
    {inp : SymInput L v (shapes v) n} {fresh : TTerm .int} {valid : TTerm .bool} {s : State v} {shown : List (TTerm .bool × TTerm (L.sort .id))} {seen : List IdV}
    (hn : fresh.denote M = .int (Int.ofNat s.fresh)) (hvt : inp.validT L fresh = .ok valid) (hH : Holds M valid)
    (hK : Holds M (inp.knownT L shown)) (hs : IdsExact M L shown seen) (hsrt : ∀ t ∈ inp.tys, (L.srt? t).isSome = true)
    (hnu : ∀ t a b, inp ≠ .unmatched t a b) {x : Input v} (hdec : inp.decode M L hc = some x) : x.Shown T seen s := by
  cases inp with
  | command i ci ii =>
    simp only [SymInput.decode] at hdec
    obtain ⟨c, hcd, hdec⟩ := Option.bind_eq_some_iff.1 hdec
    obtain ⟨xi, hxd, rfl⟩ := Option.map_eq_some_iff.1 hdec
    simp only [SymInput.validT] at hvt
    obtain ⟨cc, hcc, hvt⟩ := bind_ok.1 hvt
    obtain ⟨cx, hcx, hvt⟩ := bind_ok.1 hvt
    cases pure_ok.1 hvt
    simp only [SymInput.tys, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsrt
    obtain ⟨hH1, hH2⟩ := (holds_andT _ _).1 hH
    obtain ⟨hK1, hK2⟩ := (holds_andT _ _).1 hK
    refine ⟨fun P hP => ⟨names_valid hL hn hsrt.1 hc (need_ok.1 hcc) hH1 hcd P hP,
      names_valid hL hn hsrt.2 _ (need_ok.1 hcx) hH2 hxd P hP⟩, fun i hi => ?_⟩
    rcases List.mem_append.1 hi with hi | hi
    · exact known_ids hs T hc hK1 hcd i hi
    · exact known_ids hs T _ hK2 hxd i hi
  | query i ci ii =>
    simp only [SymInput.decode] at hdec
    obtain ⟨c, hcd, hdec⟩ := Option.bind_eq_some_iff.1 hdec
    obtain ⟨xi, hxd, rfl⟩ := Option.map_eq_some_iff.1 hdec
    obtain ⟨hK1, hK2⟩ := (holds_andT _ _).1 hK
    refine ⟨trivial, fun i hi => ?_⟩
    rcases List.mem_append.1 hi with hi | hi
    · exact known_ids hs T hc hK1 hcd i hi
    · exact known_ids hs T _ hK2 hxd i hi
  | answer k j to value =>
    simp only [SymInput.decode, decodeAnswer] at hdec
    split at hdec
    · rename_i htd
      obtain ⟨w, -, hdec⟩ := Option.bind_eq_some_iff.1 hdec
      obtain ⟨y, hyd, rfl⟩ := Option.map_eq_some_iff.1 hdec
      simp only [SymInput.validT] at hvt
      simp only [SymInput.tys, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsrt
      exact ⟨names_valid hL hn hsrt.2 htd (need_ok.1 hvt) hH hyd, known_ids hs T htd hK hyd⟩
    · cases hdec
  | unmatched t a b => exact absurd rfl (hnu t a b)
  | event i value =>
    simp only [SymInput.decode] at hdec
    obtain ⟨y, hyd, rfl⟩ := Option.map_eq_some_iff.1 hdec
    simp only [SymInput.validT] at hvt
    simp only [SymInput.tys, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hsrt
    exact ⟨names_valid hL hn hsrt _ (need_ok.1 hvt) hH hyd, known_ids hs T _ hK hyd⟩
  | clock time tm =>
    cases tm with
    | none =>
      simp only [SymInput.decode] at hdec
      obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 hdec
      exact ⟨trivial, nofun⟩
    | some p =>
      obtain ⟨j, k⟩ := p
      simp only [SymInput.decode] at hdec
      obtain ⟨t, -, hdec⟩ := Option.bind_eq_some_iff.1 hdec
      obtain ⟨y, hyd, rfl⟩ := Option.map_eq_some_iff.1 hdec
      exact ⟨trivial, known_ids hs T (v.machines.get j).key_data hK hyd⟩

theorem holds_share {t : TTerm .bool} : Holds M t.share ↔ Holds M t := by simp [Holds]

/-- Where `before` fails, no kind's out-line positions hold. -/
theorem shows_none {α : Type} (pick : α → TTerm .bool) (sh : α → List (TTerm .bool × TTerm (L.sort .id))) :
    (xs : List α) → (before : TTerm .bool) → ¬ Holds M before →
    IdsExact M L ((xs.zip (firstPicks (xs.map pick) before)).flatMap fun p => guardIds p.2 (sh p.1)) []
  | [], _, _ => .nil
  | x :: xs, before, hb => by
    simp only [List.map_cons, firstPicks, List.zip_cons_cons, List.flatMap_cons]
    exact (IdsExact.guard_neg (fun h => hb ((holds_andT _ _).1 h).1) _).append
      (shows_none pick sh xs _ fun h => hb ((holds_andT _ _).1 (holds_share.1 h)).1)

/-- The positions an unrolled step shows are the ones of the first kind it picks. -/
theorem shows_exact {α : Type} (pick : α → TTerm .bool) (sh : α → List (TTerm .bool × TTerm (L.sort .id))) {l : List IdV} :
    (xs : List α) → (before : TTerm .bool) → Holds M before → {y : α} →
    xs.find? (fun a => ((pick a).denote M).toBool) = some y → IdsExact M L (sh y) l →
    IdsExact M L ((xs.zip (firstPicks (xs.map pick) before)).flatMap fun p => guardIds p.2 (sh p.1)) l
  | [], _, _, _, h, _ => by cases h
  | x :: xs, before, hb, y, hy, hl => by
    simp only [List.map_cons, firstPicks, List.zip_cons_cons, List.flatMap_cons]
    rw [List.find?_cons] at hy
    split at hy
    · rename_i hx
      cases hy
      have := (hl.guard ((holds_andT _ _).2 ⟨hb, hx⟩)).append
        (shows_none (L := L) pick sh xs (TTerm.share (andT before (.not (pick x)))) fun h =>
          (holds_not _).1 ((holds_andT _ _).1 (holds_share.1 h)).2 hx)
      simpa using this
    · rename_i hx
      have hx' : ¬ Holds M (pick x) := by simpa [Holds] using hx
      have := (IdsExact.guard_neg (M := M) (L := L) (g := andT before (pick x)) (fun h => hx' ((holds_andT _ _).1 h).2)
        (sh x)).append
        (shows_exact pick sh xs _ (holds_share.2 ((holds_andT _ _).2 ⟨hb, (holds_not _).2 hx'⟩)) hy hl)
      simpa using this

end

section
variable {M : Model} {L : Layout} {T : List TypeDecl} {v : ServiceV}

theorem denote_ite_pos {c : TTerm .bool} {s : SmtSort} (h : Holds M c) (a b : TTerm s) : (TTerm.ite c a b).denote M = a.denote M := by
  simp only [TTerm.denote, show (c.denote M).toBool = true from h, ite_true]

theorem denote_ite_neg {c : TTerm .bool} {s : SmtSort} (h : ¬ Holds M c) (a b : TTerm s) : (TTerm.ite c a b).denote M = b.denote M := by
  simp only [TTerm.denote, show (c.denote M).toBool = false by simpa [Holds, TTerm.raw_denote, TTerm.denotes_eq_map] using h]; rfl

theorem machinesRel_ite_pos {c : TTerm .bool} (h : Holds M c) : (ms : List (MachineV v.records v.event)) →
    (a b : PerMachine (fun m => TTerm (L.sort m.table)) ms) → (sms : Step.Machines ms) → MachinesRel M L T ms a sms →
    MachinesRel M L T ms (PerMachine.zipWith (fun x y => TTerm.ite c x y) a b) sms
  | [], .nil, .nil, .nil, _ => trivial
  | _ :: ms, .cons _ xs, .cons _ ys, .cons _ sms, h' => by
    obtain ⟨h1, h2⟩ := h'
    exact ⟨by simpa only [TTerm.raw, TTerm.raws_eq, denote_ite_pos h, TTerm.raw_denote, TTerm.map_raw_denotes] using h1, machinesRel_ite_pos h ms xs ys sms h2⟩

theorem machinesRel_ite_neg {c : TTerm .bool} (h : ¬ Holds M c) : (ms : List (MachineV v.records v.event)) →
    (a b : PerMachine (fun m => TTerm (L.sort m.table)) ms) → (sms : Step.Machines ms) → MachinesRel M L T ms b sms →
    MachinesRel M L T ms (PerMachine.zipWith (fun x y => TTerm.ite c x y) a b) sms
  | [], .nil, .nil, .nil, _ => trivial
  | _ :: ms, .cons _ xs, .cons _ ys, .cons _ sms, h' => by
    obtain ⟨h1, h2⟩ := h'
    exact ⟨by simpa only [TTerm.raw, TTerm.raws_eq, denote_ite_neg h, TTerm.raw_denote, TTerm.map_raw_denotes] using h1, machinesRel_ite_neg h ms xs ys sms h2⟩

variable {shs : List (PendingShape v.event)}

/-- Where `c` holds, the state whose components are `a`'s where `c` holds denotes what `a` denotes. -/
theorem stateRel_ite_pos {c : TTerm .bool} (h : Holds M c) {a : SymState L v shs} (b : SymState L v shs) {s : State v}
    (hR : StateRel M L T shs a s) : StateRel M L T shs (SymState.ite c a b) s where
  records := by simpa only [SymState.ite, TTerm.raw, TTerm.raws_eq, denote_ite_pos h, TTerm.raw_denote, TTerm.map_raw_denotes] using hR.records
  now := by simpa only [SymState.ite, TTerm.raw, TTerm.raws_eq, denote_ite_pos h, TTerm.raw_denote, TTerm.map_raw_denotes] using hR.now
  fresh := by simpa only [SymState.ite, TTerm.raw, TTerm.raws_eq, denote_ite_pos h, TTerm.raw_denote, TTerm.map_raw_denotes] using hR.fresh
  nextId := by simpa only [SymState.ite, TTerm.raw, TTerm.raws_eq, denote_ite_pos h, TTerm.raw_denote, TTerm.map_raw_denotes] using hR.nextId
  pending := by simpa only [SymState.ite, TTerm.raw, TTerm.raws_eq, denote_ite_pos h, TTerm.raw_denote, TTerm.map_raw_denotes] using hR.pending
  machines := machinesRel_ite_pos h _ _ _ _ hR.machines

theorem stateRel_ite_neg {c : TTerm .bool} (h : ¬ Holds M c) (a : SymState L v shs) {b : SymState L v shs} {s : State v}
    (hR : StateRel M L T shs b s) : StateRel M L T shs (SymState.ite c a b) s where
  records := by simpa only [SymState.ite, TTerm.raw, TTerm.raws_eq, denote_ite_neg h, TTerm.raw_denote, TTerm.map_raw_denotes] using hR.records
  now := by simpa only [SymState.ite, TTerm.raw, TTerm.raws_eq, denote_ite_neg h, TTerm.raw_denote, TTerm.map_raw_denotes] using hR.now
  fresh := by simpa only [SymState.ite, TTerm.raw, TTerm.raws_eq, denote_ite_neg h, TTerm.raw_denote, TTerm.map_raw_denotes] using hR.fresh
  nextId := by simpa only [SymState.ite, TTerm.raw, TTerm.raws_eq, denote_ite_neg h, TTerm.raw_denote, TTerm.map_raw_denotes] using hR.nextId
  pending := by simpa only [SymState.ite, TTerm.raw, TTerm.raws_eq, denote_ite_neg h, TTerm.raw_denote, TTerm.map_raw_denotes] using hR.pending
  machines := machinesRel_ite_neg h _ _ _ _ hR.machines

/-- A step that takes a counter and leaves the rest. -/
theorem stateRel_bump {S : SymState L v shs} {s : State v} (hR : StateRel M L T shs S s) :
    StateRel M L T shs { S with fresh := .add S.fresh (.int 1) } { s with fresh := s.fresh + 1 } where
  records := hR.records
  now := hR.now
  fresh := by simp only [TTerm.denote, hR.fresh, Val.toInt]; rfl
  nextId := hR.nextId
  pending := hR.pending
  machines := hR.machines

/-- A step's end: its `ok` term holds exactly when the result takes place (an end never refuses, so exactly when it does
not fault), and then the state its terms end with denotes the result's state. -/
theorem finished_after {fo : FinishOut L v shs} {s0 : State v} {a : Step.Acc v} {r : Result v}
    (hf : Finished M L T shs fo s0 a r) {now : TTerm .int}
    (hnow : now.denote M = .int a.state.now) :
    (Holds M fo.ok ↔ r.outcome.taken = true) ∧ (Holds M fo.ok → StateRel M L T shs (fo.state now) r.state) := by
  obtain ⟨hF, hm⟩ := hf
  have hok : Holds M fo.ok ↔ ¬ Holds M fo.settle.faultT ∧ brokenIn M fo.invariants = [] ∧
      checksBroken M v.machines fo.checks = [] := by
    simp only [FinishOut.ok, holds_andT, holds_not, holds_allT_rules]
    exact and_congr_right fun _ => and_congr_right fun _ => ⟨nil_of_instHold _ _, instHold_of_nil _ _⟩
  cases hfo : fo.settle.fault? M with
  | some f =>
    rw [hfo] at hm hF
    subst hm
    have hn : ¬ Holds M fo.ok := fun h => (hok.1 h).1 (by simp [Holds, hF, Val.toBool])
    exact ⟨⟨fun h => absurd h hn, fun h => by simp [Outcome.taken] at h⟩, fun h => absurd h hn⟩
  | none =>
    rw [hfo] at hm hF
    have hF' : ¬ Holds M fo.settle.faultT := by simp [Holds, hF, Val.toBool]
    simp only at hm
    split at hm
    · rename_i n rest hl
      subst hm
      have hn : ¬ Holds M fo.ok := fun h => by
        obtain ⟨-, h1, h2⟩ := hok.1 h
        rw [h1, h2] at hl
        cases hl
      exact ⟨⟨fun h => absurd h hn, fun h => by simp [Outcome.taken] at h⟩, fun h => absurd h hn⟩
    · rename_i hl
      obtain ⟨⟨recs, ms, fr, evs, ps⟩, -, rfl, hrec, hms, hfr, hni, hpend, -⟩ := hm
      have hok' : Holds M fo.ok := hok.2 ⟨hF', by simpa only [List.append_eq_nil_iff, List.map_eq_nil_iff] using hl⟩
      refine ⟨⟨fun _ => by simp [EndVals.result, Outcome.taken], fun _ => hok'⟩, fun _ => ⟨hrec, hnow, ?_, hni, hpend, hms⟩⟩
      simpa [FinishOut.state, EndVals.result] using hfr

/-- `after_rel` for every kind of step's terms but an answer that names no request. -/
theorem after_rel_matched {n : Nat} {hc : v.caller.isData = true} {S : SymState L v (shapes v)} {s : State v}
    (hR : StateRel M L T (shapes v) S s) {inp : SymInput L v (shapes v) n} {out : StepOut L v (shapes v) inp.stepKind} {x : Input v}
    (hx : inp.decode M L hc = some x) (hrel : out.Rel M L T (shapes v) s x (step T v s x))
    (hnu : ∀ ty a b, inp ≠ .unmatched ty a b) :
    (Holds M (out.after S inp).1 ↔ (step T v s x).outcome.taken = true) ∧
    (Holds M (out.after S inp).1 → StateRel M L T (shapes v) (out.after S inp).2 (step T v s x).state) := by
  cases inp with
  | command i sc si =>
    obtain ⟨caller, input, rfl, -, -⟩ := decode_command hx
    cases out with
    | command o =>
      generalize step T v s _ = r at hrel ⊢
      simp only [StepOut.Rel, CommandOut.Rel] at hrel
      simp only [StepOut.after, holds_andT, holds_or, holds_not, holds_allT_rules]
      have hbump := stateRel_bump hR
      have notAdm : ¬ (Holds M o.callerOk ∧ brokenIn M o.rules = [] ∧ Holds M o.decided.ok) →
          r.state = { s with fresh := s.fresh + 1 } → r.outcome.taken = true →
          (((¬ (Holds M o.callerOk ∧ brokenIn M o.rules = [] ∧ Holds M o.decided.ok) ∨
              brokenIn M o.decided.ensures = []) ∧
            (¬ ((Holds M o.callerOk ∧ brokenIn M o.rules = [] ∧ Holds M o.decided.ok) ∧
              brokenIn M o.decided.ensures = []) ∨ Holds M o.finish.ok)) ↔ r.outcome.taken = true) ∧
          (((¬ (Holds M o.callerOk ∧ brokenIn M o.rules = [] ∧ Holds M o.decided.ok) ∨
              brokenIn M o.decided.ensures = []) ∧
            (¬ ((Holds M o.callerOk ∧ brokenIn M o.rules = [] ∧ Holds M o.decided.ok) ∧
              brokenIn M o.decided.ensures = []) ∨ Holds M o.finish.ok)) → StateRel M L T (shapes v) (SymState.ite (andT (andT o.callerOk (andT (allT (o.rules.map (·.2)))
            o.decided.ok)) (allT (o.decided.ensures.map (·.2)))) (o.finish.state S.now)
              { S with fresh := .add S.fresh (.int 1) }) r.state) := fun hadm hst hno =>
        ⟨⟨fun _ => hno, fun _ => ⟨.inl hadm, .inl fun h => hadm h.1⟩⟩, fun _ => hst ▸ stateRel_ite_neg
          (by simp only [holds_andT, holds_allT_rules]; exact fun h => hadm h.1) _ hbump⟩
      split at hrel
      · rename_i hcall
        have hcall' : Holds M o.callerOk := hcall
        split at hrel
        · rename_i m ms hr
          subst hrel
          exact notAdm (fun h => by rw [hr] at h; cases h.2.1) rfl rfl
        · rename_i hr
          split at hrel
          · rename_i hok
            have hok' : Holds M o.decided.ok := hok
            have hadm : Holds M o.callerOk ∧ brokenIn M o.rules = [] ∧ Holds M o.decided.ok := ⟨hcall', hr, hok'⟩
            split at hrel
            · rename_i m ms he
              subst hrel
              have hne : ¬ brokenIn M o.decided.ensures = [] := by simp [he]
              exact ⟨⟨fun h => (hne (h.1.resolve_left fun h' => h' hadm)).elim, fun h => by simp [Outcome.taken] at h⟩,
                fun h => (hne (h.1.resolve_left fun h' => h' hadm)).elim⟩
            · rename_i he
              have hreach : Holds M (andT (andT o.callerOk (andT (allT (o.rules.map (·.2))) o.decided.ok))
                  (allT (o.decided.ensures.map (·.2)))) := by
                simp only [holds_andT, holds_allT_rules]; exact ⟨hadm, he⟩
              have fin := finished_after hrel (now := S.now) hR.now
              exact ⟨⟨fun h => fin.1.1 (h.2.resolve_left fun h' => h' ⟨hadm, he⟩),
                fun h => ⟨.inr he, .inr (fin.1.2 h)⟩⟩,
                fun h => stateRel_ite_pos hreach _ (fin.2 (h.2.resolve_left fun h' => h' ⟨hadm, he⟩))⟩
          · rename_i hok
            obtain ⟨hst, j, hj, -⟩ := hrel
            exact notAdm (fun h => hok h.2.2) hst (by rw [hj]; rfl)
      · rename_i hcall
        subst hrel
        exact notAdm (fun h => hcall h.1) rfl rfl
  | query i sc si =>
    obtain ⟨caller, input, rfl, -, -⟩ := decode_query hx
    cases out with
    | query o =>
      have htaken : (step T v s (.query i caller input)).outcome.taken = true := by
        obtain ⟨hl, hb, hs⟩ := Step.query_done T s i caller input
        rw [hs]
        obtain ⟨w, rfl, -⟩ | ⟨o, rfl, -⟩ := Step.done_inv T hb <;> rfl
      refine ⟨⟨fun _ => htaken, fun _ => holds_tt⟩, fun _ => ?_⟩
      simp only [StepOut.after]
      rw [hrel.1]
      exact hR
  | unmatched t to value => exact absurd rfl (hnu t to value)
  | answer k j to value =>
    obtain ⟨-, to, value, rfl, -, -⟩ := decode_answer hx
    cases out with
    | answer o =>
      generalize step T v s _ = r at hrel ⊢
      simp only [StepOut.Rel, AnswerOut.Rel] at hrel
      simp only [StepOut.after, holds_andT, holds_allT_rules]
      split at hrel
      · rename_i m ms hr
        subst hrel
        have hn : ¬ brokenIn M o.rules = [] := by simp [hr]
        exact ⟨⟨fun h => absurd h.1 hn, fun h => by simp [Outcome.taken] at h⟩, fun h => absurd h.1 hn⟩
      · rename_i hr
        have fin := finished_after hrel (now := S.now) hR.now
        exact ⟨⟨fun h => fin.1.1 h.2, fun h => ⟨hr, fin.1.2 h⟩⟩, fun h => fin.2 h.2⟩
  | event i sv =>
    obtain ⟨value, rfl, -⟩ := decode_event hx
    cases out with
    | event o => exact finished_after hrel hR.now
  | clock st tm =>
    obtain ⟨time, t, rfl, hst, -⟩ := decode_clock hx
    cases out with
    | clock o =>
      generalize step T v s _ = r at hrel ⊢
      simp only [StepOut.Rel, ClockOut.Rel] at hrel
      simp only [StepOut.after, ClockOut.taken, holds_andT]
      have refused : ∀ w, ¬ (Holds M o.forward ∧ Holds M o.timely ∧ Holds M o.found) →
          r = ⟨s, .halted (.refused w), [], []⟩ →
          ((((Holds M o.forward ∧ Holds M o.timely ∧ Holds M o.found) ∧ Holds M o.finish.ok) ↔ r.outcome.taken = true) ∧
            (((Holds M o.forward ∧ Holds M o.timely ∧ Holds M o.found) ∧ Holds M o.finish.ok) →
              StateRel M L T (shapes v) (o.finish.state st) r.state)) := fun _ hn hr => by
        subst hr
        exact ⟨⟨fun h => absurd h.1 hn, fun h => by simp [Outcome.taken] at h⟩, fun h => absurd h.1 hn⟩
      split at hrel
      · rename_i hfw
        have hfw' : Holds M o.forward := hfw
        split at hrel
        · rename_i hti
          have hti' : Holds M o.timely := hti
          split at hrel
          · rename_i hfd
            have hfd' : Holds M o.found := hfd
            have fin := finished_after hrel (now := st) hst
            exact ⟨⟨fun h => fin.1.1 h.2, fun h => ⟨⟨hfw', hti', hfd'⟩, fin.1.2 h⟩⟩, fun h => fin.2 h.2⟩
          · rename_i hfd
            exact refused _ (fun h => hfd h.2.2) hrel
        · rename_i hti
          exact refused _ (fun h => hti h.2.1) hrel
      · rename_i hfw
        exact refused _ (fun h => hfw h.1) hrel


/-- What an unrolled step's terms leave: where a step's terms say what its result from `s` is, the step's `ok` term
holds exactly where the step takes place (neither faults nor is refused, `Outcome.taken`), and then the state
`StepOut.after` reads off the terms denotes the result's state. So a model of an unrolled run takes only steps that
take place, and every run whose steps take place is one. An answer that names no request is refused and its `ok` term
is false. -/
theorem after_rel {n : Nat} {hc : v.caller.isData = true} {S : SymState L v (shapes v)} {s : State v}
    (hR : StateRel M L T (shapes v) S s) {inp : SymInput L v (shapes v) n} {out : StepOut L v (shapes v) inp.stepKind} {x : Input v}
    (hx : inp.decode M L hc = some x) (hrel : out.Rel M L T (shapes v) s x (step T v s x)) :
    (Holds M (out.after S inp).1 ↔ (step T v s x).outcome.taken = true) ∧
    (Holds M (out.after S inp).1 → StateRel M L T (shapes v) (out.after S inp).2 (step T v s x).state) := by
  by_cases hu : ∃ ty a b, inp = .unmatched ty a b
  · obtain ⟨ty, a, b, rfl⟩ := hu
    cases out with | unmatched u => ?_
    have hf : ¬ Holds M (StepOut.after (L := L) (n := n) S (.unmatched ty a b) (.unmatched u)).1 := by
      simp [StepOut.after, Holds, TTerm.denote, Val.toBool]
    refine ⟨⟨fun h => (hf h).elim, fun ht => ?_⟩, fun h => (hf h).elim⟩
    cases x with
    | answer => simp only [StepOut.Rel] at hrel; rw [hrel] at ht; cases ht
    | _ => simp only [StepOut.Rel] at hrel
  · exact after_rel_matched hR hx hrel fun ty a b h => hu ⟨ty, a, b, h⟩

end

section
variable {M : Model} {L : Layout}

/-- A collection's constant: the slots hold the items in order, then the default items in free slots. -/
theorem collT_some {c : Ty} {item : List Ty} {xs : List (SlotItems (item.map L.sort))}
    {hs : L.sort c = .dt (L.dtOf c)} {a : TTerm (L.sort c)} (h : collT L c item xs hs = some a) :
    ∃ d n dt sv, L.coll? c item = some (d, n, dt) ∧ sv.length = n ∧
      a.denote M = slotsVal d dt sv ∧ (∀ p ∈ sv, p.2.length = item.length) ∧
      occupied sv = xs.map fun x => SlotItems.denotes M x := by
  unfold collT at h
  cases h1 : L.coll? c item with
  | none => simp [h1] at h
  | some p =>
    obtain ⟨d, n, dt⟩ := p
    cases h3 : defaultItems L item with
    | error e => simp [h1, h3, Except.toOption] at h
    | ok dflt =>
      simp only [h1, h3, Except.toOption, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · rename_i hle
        cases h
        refine ⟨d, n, dt, (xs.map fun x => (true, SlotItems.denotes M x)) ++
          List.replicate (n - xs.length) (false, SlotItems.denotes M dflt), rfl, by simp; omega, ?_, ?_, ?_⟩
        · simp only [slotsTerm, slotTerm, List.map_cons, Layout.dtOf_eq (Layout.coll?_eq.1 h1).1, TTerm.denote_share, TTerm.denote, slotsVal, List.map_append, List.map_map, List.map_replicate, TTerm.denote_cast, TTerm.denotes_eq_map, SlotItems.map_sigmas]
          congr 2
          · exact List.map_congr_left fun x _ => by simp [slotTerm, TTerm.denote]
        · intro p hp
          simp only [List.mem_append, List.mem_map, List.mem_replicate] at hp
          rcases hp with ⟨x, -, rfl⟩ | ⟨-, rfl⟩
          · simp [SlotItems.length_denotes]
          · simp [SlotItems.length_denotes]
        · simp [occupied, List.filterMap_append, List.filterMap_map, Function.comp_def]
      · cases h

/-- An empty collection's constant denotes the empty collection. -/
theorem collT_nil_rel {k w : Ty} {x : (Ty.table k w).den} (hx : x.1 = []) {hs : L.sort (.table k w) = _}
    {a : TTerm (L.sort (.table k w))} (h : collT L (.table k w) [k, w] [] hs = some a) :
    RelV L (.table k w) x (a.denote M) := by
  obtain ⟨d, n, dt, sv, hco, hl, hv, hw, hocc⟩ := collT_some (M := M) h
  refine ⟨d, n, dt, sv, hco, hl, hv, hw, x.1, .refl _, ?_⟩
  unfold Holds2
  rw [hocc, hx]
  trivial


end

section
variable {M : Model} {L : Layout} {T : List TypeDecl} {v : ServiceV}

theorem machinesRel_share : (ms : List (MachineV v.records v.event)) → (xs : PerMachine (fun m => TTerm (L.sort m.table)) ms) →
    (sms : Step.Machines ms) → MachinesRel M L T ms xs sms → MachinesRel M L T ms (xs.map TTerm.share) sms
  | [], .nil, .nil, _ => trivial
  | _ :: ms, .cons _ xs, .cons _ sms, h => by
    obtain ⟨h1, h2⟩ := h
    exact ⟨by simpa only [TTerm.raw_share, TTerm.denote_share] using h1, machinesRel_share ms xs sms h2⟩

theorem stateRel_share {shs : List (PendingShape v.event)} {S : SymState L v shs} {s : State v}
    (hR : StateRel M L T shs S s) : StateRel M L T shs S.share s where
  records := by simpa only [SymState.share, TTerm.raw_share, TTerm.denote_share] using hR.records
  now := by simpa only [SymState.share, TTerm.raw_share, TTerm.denote_share] using hR.now
  fresh := by simpa only [SymState.share, TTerm.raw_share, TTerm.denote_share] using hR.fresh
  nextId := by simpa only [SymState.share, TTerm.raw_share, TTerm.denote_share] using hR.nextId
  pending := by simpa only [SymState.share, TTerm.raw_share, TTerm.denote_share] using hR.pending
  machines := machinesRel_share _ _ _ hR.machines

/-- A chain of states chosen by conditions denotes the state of the first condition that holds. -/
theorem foldr_ite_rel {α : Type} {shs : List (PendingShape v.event)} (g : α → TTerm .bool) (a : α → SymState L v shs)
    (S : SymState L v shs) {s : State v} : (l : List α) → {y : α} →
    l.find? (fun x => ((g x).denote M).toBool) = some y → StateRel M L T shs (a y) s →
    StateRel M L T shs (l.foldr (fun x r => SymState.ite (g x) (a x) r) S) s
  | [], _, h, _ => by cases h
  | x :: l, y, h, hR => by
    rw [List.find?_cons] at h
    simp only [List.foldr_cons]
    split at h
    · rename_i hx
      cases h
      exact stateRel_ite_pos hx _ hR
    · rename_i hx
      exact stateRel_ite_neg (by simpa [Holds] using hx) _ (foldr_ite_rel g a S l h hR)

variable (L T) in
/-- What a model says of an unrolled step from `s` on `x`: it takes a kind whose input decodes to `x` and whose terms
say what the step's result is, the step takes place (neither faults nor is refused), the state after the step denotes
the result's state, and the state before it denotes `s`. -/
def StepAt (M : Model) (hc : v.caller.isData = true) {n : Nat} (st : UnrollStep L v n) (s : State v) (x : Input v) :
    Prop :=
  (∃ k, st.taken M = some k ∧ k.1.decode M L hc = some x ∧
    k.2.out.Rel M L T (shapes v) s x (step T v s x)) ∧
  (step T v s x).outcome.taken = true ∧ StateRel M L T (shapes v) st.after (step T v s x).state ∧
  StateRel M L T (shapes v) st.before s

variable (L T) in
/-- A model's unrolled steps from `s` are a run on the inputs `xs`: each step decodes to its input and is that step. -/
def UnrollRun (M : Model) (hc : v.caller.isData = true) {n : Nat} : State v → List (UnrollStep L v n) → List (Input v) →
    Prop
  | _, [], [] => True
  | s, st :: sts, x :: xs => st.decode M L hc = some x ∧ StepAt L T M hc st s x ∧
    UnrollRun M hc (step T v s x).state sts xs
  | _, _, _ => False

variable {P : List AnySite} (chk : Checked P T v) (senv : ServiceEnv L v (shapes v))

/-- One unrolled step in a model of its assertions, from terms that denote the run's state `s`, after steps whose
shown positions are exactly the ids `seen`, is the step from `s` on the input it decodes to; that input is one
`Input.Shown` allows after `seen`, and the step's own shown positions are exactly the ids its result shows. -/
theorem unrollOne_at (hL : SortedLayout L) (S : SymState L v (shapes v)) (shown : List (TTerm .bool × TTerm (L.sort .id))) (i b : Nat) (f : Option (PickKind v)) {s : State v}
    {seen : List IdV} (hR : StateRel M L T (shapes v) S s) (hinv : Step.PendingInv P s) (hs : IdsExact M L shown seen)
    (hsrt : ∀ t ∈ (unrollOne L T P v senv .taken S shown i b f).tys, (L.srt? t).isSome = true)
    (hA : ∀ a ∈ (unrollOne L T P v senv .taken S shown i b f).asserts, Holds M a) {x : Input v}
    (hx : (unrollOne L T P v senv .taken S shown i b f).step.decode M L chk.callerData = some x) :
    StepAt L T M chk.callerData (unrollOne L T P v senv .taken S shown i b f).step s x ∧ x.Shown T seen s ∧
      IdsExact M L (unrollOne L T P v senv .taken S shown i b f).step.shows ((step T v s x).shownIds T) := by
  rcases hp : placeKinds (unrollKinds (L := L) v (shapes v) senv.nT (i != 0)) (b + 1) with ⟨inps, e⟩
  simp only [unrollOne, hp] at hA hx hsrt ⊢
  generalize hoks : ((inps.filter fun inp => f.all (· == inp.kind)).map fun inp => unrollKind L T P v senv .taken S shown (.var b) inp).filterMap
    (fun | .ok x => some x | .error _ => none) = oks at hA hx ⊢
  have hok : ∀ y ∈ oks, ∃ inp ∈ inps, unrollKind L T P v senv .taken S shown (.var b) inp = .ok y := fun y hy => by
    rw [← hoks] at hy
    obtain ⟨r, hrm, hro⟩ := List.mem_filterMap.1 hy
    obtain ⟨inp, hi, rfl⟩ := List.mem_map.1 hrm
    refine ⟨inp, (List.mem_filter.1 hi).1, ?_⟩
    cases hu : unrollKind L T P v senv .taken S shown (.var b) inp with
    | error _ => simp [hu] at hro
    | ok x0 => simp [hu] at hro; rw [hro]
  have hpick : ∀ y ∈ oks, y.picks = selectsT (.var b) y.kind := fun y hy => by
    obtain ⟨inp, -, hu⟩ := hok y hy
    obtain ⟨t, -, -, -, -, -, rfl⟩ := unrollKind_ok senv hu
    rfl
  simp only [UnrollStep.decode, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
  obtain ⟨⟨inp, t⟩, hy, hdec⟩ := hx
  have htaken := hy
  simp only [UnrollStep.taken, UnrollStep.picks] at hy
  rw [List.find?_map] at hy
  obtain ⟨y, hyf, hyeq⟩ := Option.map_eq_some_iff.1 hy
  have hym := List.mem_of_find?_eq_some hyf
  have hyp : Holds M (selectsT (.var b) y.kind) := by
    have h := List.find?_some hyf
    simp only [Function.comp_def] at h
    exact h
  obtain ⟨inp', hinp', hkind⟩ := hok y hym
  obtain ⟨t', valid, wf, henc, hvt, -, hyv⟩ := unrollKind_ok senv hkind
  have hassert : Holds M y.assert := hA _ (List.mem_append_left _ (List.mem_map_of_mem hym))
  have hfind : oks.find? (fun x => (x.picks.denote M).toBool) = some y := by
    rw [List.find?_eq_some_iff_append] at hyf ⊢
    obtain ⟨hy1, as, bs, heq, hnot⟩ := hyf
    refine ⟨by rw [hpick y hym]; exact hy1, as, bs, heq, fun a ha => ?_⟩
    rw [hpick a (heq ▸ List.mem_append_left _ ha)]
    exact hnot a ha
  rw [hyv] at hyeq hassert hyp hfind
  simp only at hyeq hyp
  cases hyeq
  simp only at hdec
  simp only [holds_or, holds_not, holds_andT] at hassert
  obtain ⟨-, -, hcodes, hsites, hcond, hokH, hvalid, hknown⟩ := hassert.resolve_left fun h => h hyp
  have hcase := ((holds_andT _ _).1 hyp).2
  have ex := step_encode chk senv hR hinv hdec henc
  have hrel := ((ex.2 hcodes hsites hcase).2.1) hcond
  have hafter := after_rel hR hdec hrel
  have hnf := hafter.1.1 hokH
  have hnu : ∀ ty a b', inp ≠ .unmatched ty a b' := by
    rintro ty a b' rfl
    obtain ⟨_, -, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    simp [StepGoal.taken, StepOut.after, Holds, Val.toBool, TTerm.denote] at hokH
  have hsi : ∀ ty ∈ inp.tys, (L.srt? ty).isSome = true := fun ty hty =>
    hsrt ty (List.mem_append_right _ (List.mem_flatMap.2 ⟨inp, hinp', hty⟩))
  refine ⟨⟨⟨_, htaken, hdec, hrel⟩, hnf, stateRel_share ?_, hR⟩,
    input_shown hL T hR.fresh hvt hvalid hknown hs hsi hnu hdec, ?_⟩
  · exact foldr_ite_rel (fun x => x.picks) (fun x => x.after) S oks hfind (hafter.2 hokH)
  · exact shows_exact (fun x => x.picks) (fun x => x.kind.2.out.shownT L x.kind.1) oks tt holds_tt hfind
      (shown_exact hdec hrel (Outcome.taken_fault hnf))
end

theorem cast_table_length (K K' V V' : Carrier) (hk : K = K') (hv : V = V') (e : (Carrier.table K V).1 = (Carrier.table K' V').1)
    (x : (Carrier.table K V).1) : (cast e x).1.length = x.1.length := by
  subst hk; subst hv; rfl

/-- Reading a table at the structure level keeps its records. -/
theorem Ty.up_table_length (k w : Ty) (h : (Ty.table k w).isData = true) (x : (Ty.table k w).den0) :
    (Ty.up (.table k w) h x).1.length = x.1.length := by
  simp only [Ty.isData, Bool.and_eq_true] at h
  exact cast_table_length _ _ _ _ (Ty.semWith_data Dsl.val_fresh k h.1).symm
    (Ty.semWith_data Dsl.val_fresh w h.2).symm _ x

section
variable {M : Model} {L : Layout} {T : List TypeDecl} {v : ServiceV}

theorem initTables_rel : (ms : List (MachineV v.records v.event)) → {xs : PerMachine (fun m => TTerm (L.sort m.table)) ms} →
    initState.tablesOf L v ms = some xs → MachinesRel M L T ms xs (PerMachine.ofFn (fun _ => ⟨[], .nil⟩) ms)
  | [], _, h => by cases h; trivial
  | m :: ms, _, h => by
    unfold initState.tablesOf at h
    obtain ⟨t, ht, h⟩ := bind_some.1 h
    obtain ⟨rest, hrest, rfl⟩ := map_some.1 h
    refine ⟨⟨⟨[], List.Pairwise.nil⟩, ?_, by simp [instancesIn, instancesOf]⟩, initTables_rel ms hrest⟩
    have hnil : (Ty.up m.table m.table_data ⟨[], List.Pairwise.nil⟩).1 = [] := by
      have := Ty.up_table_length m.key m.state m.table_data ⟨[], List.Pairwise.nil⟩
      exact List.eq_nil_of_length_eq_zero this
    exact collT_nil_rel hnil ht

/-- The initial state's constants denote the initial state. -/
theorem init_rel {S0 : SymState L v (shapes v)} (h : initState L v = some S0) : StateRel M L T (shapes v) S0 (Step.State.init v) := by
  simp only [initState] at h
  obtain ⟨r, hr, h⟩ := bind_some.1 h
  obtain ⟨p, hp, h⟩ := bind_some.1 h
  obtain ⟨tables, ht, h⟩ := bind_some.1 h
  cases h
  obtain ⟨w, hw, hrw⟩ := embedT_denote hr M
  refine ⟨hrw.symm ▸ embed_rel _ _ w hw, rfl, rfl, rfl,
    ⟨⟨[], List.Pairwise.nil⟩, collT_nil_rel rfl hp, .nil⟩, initTables_rel v.machines ht⟩

end

end Tazuna.Smt
