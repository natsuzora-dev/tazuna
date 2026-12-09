import Tazuna.Smt.Step
import Tazuna.Smt.Like

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {ε α γ δ : Type}

theorem fwd_bind_eq {R' : γ → δ → Prop} {x : Except ε α} {f : α → Except ε γ} {g : α → Except ε δ}
    (hf : ∀ a, x = .ok a → Fwd R' (f a) (g a)) : Fwd R' (x >>= f) (x >>= g) := by
  cases x with
  | error _ => trivial
  | ok a => exact hf a rfl

end

section
variable {L : Layout}

def RulesLike {t : Ty} (rc : RulesCode L t) : Prop := ∀ x ∈ rc, Like (.fn [t] .bool) x.2 x.2

theorem like_self_of {t : Ty} {x : Except EncodeGap (Code L t × Term .bool)} (h : Fwd (EncLike t) x x)
    {c : Code L t} {k : Term .bool} (hx : x = .ok (c, k)) : Like t c c := by
  obtain ⟨b, hb, hl⟩ := fwd_ok_of h hx
  rw [hx] at hb
  cases hb
  exact hl

theorem closure_self {t : Ty} (f : Closure t) {c : Code L t} {k : Term .bool} (h : f.code L = .ok (c, k)) :
    Like t c c :=
  like_self_of (Closure.code_like f) h

theorem termLike_sorted {t : Ty} {c c' : Code L t} {h : t.termCoded = true} (hl : Like t c c') :
    TermLike (Code.sorted t c h) (Code.sorted t c' h) := by
  obtain ⟨y, hy, hxy⟩ := like_sorted? (Code.sorted?_eq (h := h)) hl
  rw [Code.sorted?_eq (h := h)] at hy
  cases hy
  exact hxy

theorem fwd_sortedE_tc {t : Ty} (ht : t.termCoded = true) (c c' : Code L t) :
    Fwd (fun _ _ => True) (Code.sortedE t c) (Code.sortedE t c') :=
  fwd_need fun _ _ => ⟨_, Code.sorted?_eq (h := ht), trivial⟩

theorem fwd_eqCode_tc {t : Ty} (ht : t.termCoded = true) (x x' y y' : Code L t) :
    Fwd (fun _ _ => True) (eqCode L t x y) (eqCode L t x' y') := by
  unfold eqCode
  exact fwd_bind_same fun _ => fwd_bind (fwd_sortedE_tc ht _ _) fun _ _ _ => fwd_bind (fwd_sortedE_tc ht _ _)
    fun _ _ _ => fwd_ok trivial

theorem fwd_rulesApply {t : Ty} {x x' : Code L t} (hx : Like t x x') :
    {rc : RulesCode L t} → RulesLike rc → Fwd (fun _ _ => True) (rc.apply x) (rc.apply x')
  | [], _ => fwd_ok trivial
  | (_, _) :: _, hrc => by
    simp only [RulesCode.apply]
    exact fwd_bind (hrc _ List.mem_cons_self _ _ ⟨hx, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
      fwd_bind (fwd_rulesApply hx fun y hy => hrc y (List.mem_cons_of_mem _ hy)) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
        fwd_ok trivial

theorem ruleCodes_like {t : Ty} : (rs : List (RuleV t)) → ∀ rc k, RuleV.codes L rs = .ok (rc, k) → RulesLike rc
  | [], _, _, h => by cases h; intro _ h; cases h
  | r :: rs, rc, k, h => by
    simp only [RuleV.codes] at h
    obtain ⟨⟨f, c1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨⟨fs, c2⟩, h2, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact closure_self _ h1
    · exact ruleCodes_like rs _ _ h2 x hx

theorem serviceCode_like {v : ServiceV} {fin : ServiceCode L v} (h : ServiceCode.of L v = .ok fin) :
    Like _ fin.apply fin.apply ∧ RulesLike fin.invariants := by
  obtain ⟨h1, h2⟩ := ServiceCode.of_ok h
  exact ⟨closure_self _ h1, ruleCodes_like _ _ _ h2⟩

structure CommandLike {r e c : Ty} {x : CommandV r e c} (cc : CommandCode L x) : Prop where
  accepts : RulesLike cc.accepts
  decide : Like _ cc.decide cc.decide
  ensures : RulesLike cc.ensures

theorem commandCode_like {r e c : Ty} {x : CommandV r e c} {cc : CommandCode L x} {k : Term .bool}
    (h : CommandCode.of L x = .ok (cc, k)) : CommandLike cc := by
  simp only [CommandCode.of] at h
  obtain ⟨⟨a, c1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨⟨d, c2⟩, h2, h⟩ := bind_ok.1 h
  obtain ⟨⟨n, c3⟩, h3, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  exact ⟨ruleCodes_like _ _ _ h1, closure_self _ h2, ruleCodes_like _ _ _ h3⟩

theorem queryCode_like {r c : Ty} {q : QueryV r c} {qc : QueryCode L q} {k : Term .bool}
    (h : QueryCode.of L q = .ok (qc, k)) : RulesLike qc.accepts ∧ Like _ qc.resolve qc.resolve := by
  simp only [QueryCode.of] at h
  obtain ⟨⟨a, c1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨⟨d, c2⟩, h2, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  exact ⟨ruleCodes_like _ _ _ h1, closure_self _ h2⟩

theorem reactCode_like {r e : Ty} {m : MachineV r e} {rc : ReactCode L m} {k : Term .bool}
    (h : ReactCode.of L m = .ok (rc, k)) :
    Like _ rc.instances rc.instances ∧ Like _ rc.on rc.on ∧ Like _ rc.effect rc.effect := by
  simp only [ReactCode.of] at h
  obtain ⟨⟨a, c1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨⟨o, c2⟩, h2, h⟩ := bind_ok.1 h
  obtain ⟨⟨x, c3⟩, h3, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  exact ⟨closure_self _ h1, closure_self _ h2, closure_self _ h3⟩

theorem timerCode_like {r e : Ty} {m : MachineV r e} {tc : Code L _} {k : Term .bool}
    (h : m.timerCode L = .ok (tc, k)) : Like _ tc tc := by
  unfold MachineV.timerCode at h
  split at h
  · exact closure_self _ h
  · obtain ⟨F, -, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    exact fun _ _ _ => fwd_ok trivial

theorem likes_tupleCodes (d : Nat) (x x' : Term (.dt d)) : (Γ : List Ty) → (hd : Ty.isDatas Γ = true) →
    (hf : Ty.holdsFns Γ = false) → (i : Nat) → Likes Γ (tupleCodes (L := L) d Γ hd hf x i) (tupleCodes d Γ hd hf x' i)
  | [], _, _, _ => trivial
  | _ :: Γ, _, _, i => ⟨like_ofSorted (termLike_of_none rfl), likes_tupleCodes d x x' Γ _ _ (i + 1)⟩

theorem fwd_encodeAdmit {i c : Ty} (hi : i.termCoded = true) (hc : c.termCoded = true) {accepts : RulesCode L i}
    (ha : RulesLike accepts) (callers : List (Term (L.sort c))) (caller : Term (L.sort c))
    {input input' : Term (L.sort i)} (h : TermLike input input') :
    Fwd (fun _ _ => True) (encodeAdmit L hi hc accepts callers caller input)
      (encodeAdmit L hi hc accepts callers caller input') := by
  unfold encodeAdmit
  exact fwd_bind_same fun _ => fwd_bind (fwd_rulesApply (like_ofSorted h) ha) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_encodeOnAnswer {e t : Ty} {Γ : List Ty} (EL : FoundColl L (.list e) [e])
    (site : DataSite Γ (Ty.fn [t] (.list e))) {σ σ' : Codes L Γ} (hσ : Likes Γ σ σ') {ans ans' : Code L t}
    (ha : Like t ans ans') :
    Fwd (fun a b => Forall2 SlotLike a.1 b.1) (encodeOnAnswer L EL site σ ans) (encodeOnAnswer L EL site σ' ans') := by
  unfold encodeOnAnswer
  exact fwd_bind (Source.code_like site.toSource hσ) fun ⟨_, _⟩ ⟨_, _⟩ hoa =>
    fwd_bind (hoa _ _ ⟨ha, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok (slotsLike_slotsOf _ _ _ _ _ _)

theorem slotsLike_gateSlots {ss : List SmtSort} (f f' : Term .bool) : {S S' : List (Slot ss)} → Forall2 SlotLike S S' →
    Forall2 SlotLike (gateSlots f S) (gateSlots f' S')
  | [], [], _ => trivial
  | _ :: _, [], h | [], _ :: _, h => h.elim
  | (_, _) :: _, (_, _) :: _, ⟨h, hs⟩ => ⟨h, slotsLike_gateSlots f f' hs⟩

end

section
variable {L : Layout} {r e : Ty}

theorem fwd_hitAt (m : MachineV r e) (hk : m.key.termCoded = true) (kc kc' : Code L m.key) (sl sl' : InstanceSlot L m) :
    Fwd (fun _ _ => True) (hitAt L m hk kc sl) (hitAt L m hk kc' sl') := by
  obtain ⟨_, _, _⟩ := sl
  obtain ⟨_, _, _⟩ := sl'
  simp only [hitAt]
  exact fwd_bind (fwd_eqCode_tc hk _ _ _ _) fun _ _ _ => fwd_ok trivial

theorem fwd_firstSlots (t : Ty) (ht : t.termCoded = true) : (S S' : List (Slot [L.sort t])) →
    S.length = S'.length → (prev prev' : List (Slot [L.sort t])) → prev.length = prev'.length →
    Fwd (fun a b => a.length = b.length) (firstSlots L t ht prev S) (firstSlots L t ht prev' S')
  | [], [], _, _, _, _ => fwd_ok rfl
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => by simp at h
  | (f, x, ()) :: S, (f', x', ()) :: S', h, prev, prev', hp => by
    simp only [firstSlots]
    refine fwd_bind (fwd_mapM (R := fun _ _ => True) (R' := fun _ _ => True) (fun a b _ => ?_) (forall2_true hp))
      fun _ _ _ => ?_
    · obtain ⟨_, _, _⟩ := a
      obtain ⟨_, _, _⟩ := b
      exact fwd_bind (fwd_eqCode_tc ht _ _ _ _) fun _ _ _ => fwd_ok trivial
    · exact fwd_bind (fwd_firstSlots t ht S S' (by simpa using h) _ _ (by simp [hp])) fun _ _ hl =>
        fwd_ok (by simp [hl])

theorem fwd_reactAt (m : MachineV r e) (hk : m.key.termCoded = true) {rc : ReactCode L m}
    (hon : Like _ rc.on rc.on) (hfx : Like _ rc.effect rc.effect) (N : Found L (Ty.next m.state))
    {So So' : List (InstanceSlot L m)} (hSo : So.length = So'.length) (init dflt : Term (L.sort m.state))
    (nilT : Term (L.sort (.list (.dsl .effect [e])))) {records records' : Term (L.sort r)} {now now' : Term .int}
    {evc evc' : Code L e} (hev : Like e evc evc') (p p' : Slot [L.sort m.key] × Term .bool) :
    Fwd (fun _ _ => True) (reactAt L m hk rc N So init dflt nilT records now evc p)
      (reactAt L m hk rc N So' init dflt nilT records' now' evc' p') := by
  obtain ⟨⟨_, _, _⟩, _⟩ := p
  obtain ⟨⟨_, _, _⟩, _⟩ := p'
  simp only [reactAt, instContextT]
  refine fwd_bind (fwd_mapM (R := fun _ _ => True) (R' := fun _ _ => True) (fun a b _ => fwd_hitAt m hk _ _ a b)
    (forall2_true hSo)) fun _ _ _ => ?_
  refine fwd_bind (fwd_ctorOf _ _ _ _) fun _ _ _ => fwd_bind (hon _ _ ⟨trivial, hev, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  exact fwd_bind (fwd_ctorOf _ _ _ _) fun _ _ _ => fwd_bind (hfx _ _ ⟨trivial, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
    fwd_ok trivial

theorem fwd_encodeReact (hr : r.termCoded = true) (he : e.termCoded = true) (m : MachineV r e) (me : MachineEnv L m)
    {rc : ReactCode L m} (hrc : Like _ rc.instances rc.instances ∧ Like _ rc.on rc.on ∧ Like _ rc.effect rc.effect)
    (tbl tbl' : Term (L.sort m.table)) {records records' : Term (L.sort r)} (hrec : TermLike records records')
    (now now' : Term .int) {ev ev' : Term (L.sort e)} (hev : TermLike ev ev') :
    Fwd (fun _ _ => True) (encodeReact L hr he m me rc tbl records now ev)
      (encodeReact L hr he m me rc tbl' records' now' ev') := by
  unfold encodeReact
  refine fwd_bind_same fun ⟨_, _⟩ => fwd_bind (hrc.1 _ _ ⟨like_ofSorted hrec, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  refine fwd_bind_same fun _ => ?_
  refine fwd_bind (fwd_firstSlots _ _ _ _ (by simp [slotsOf]) _ _ rfl) fun _ _ hl => ?_
  refine fwd_bind (fwd_mapM (R := fun _ _ => True) (R' := fun _ _ => True)
    (fun a b _ => fwd_reactAt m me.key hrc.2.1 hrc.2.2 me.next (by simp [instSlotsOf, slotsOf]) _ _ _
      (like_ofSorted hev) a b) (forall2_true (by simp [List.length_zip, slotsOf, hl]))) fun _ _ _ => ?_
  exact fwd_ok trivial

theorem fwd_encodeMachine (hr : r.termCoded = true) (he : e.termCoded = true) (m : MachineV r e) (me : MachineEnv L m)
    (tbl tbl' : Term (L.sort m.table)) {records records' : Term (L.sort r)} (hrec : TermLike records records')
    (now now' : Term .int) {ev ev' : Term (L.sort e)} (hev : TermLike ev ev') :
    Fwd (fun _ _ => True) (encodeMachine L hr he m me tbl records now ev)
      (encodeMachine L hr he m me tbl' records' now' ev') := by
  unfold encodeMachine
  exact fwd_bind_eq fun ⟨_, _⟩ h => fwd_bind (fwd_encodeReact hr he m me (reactCode_like h) _ _ hrec _ _ hev)
    fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_encodeMachines (hr : r.termCoded = true) (he : e.termCoded = true) :
    (ms : List (MachineV r e)) → (mes : PerMachine (MachineEnv L) ms) →
    (xs xs' : PerMachine (fun m => Term (L.sort m.table)) ms) → {records records' : Term (L.sort r)} →
    TermLike records records' → (now now' : Term .int) → {ev ev' : Term (L.sort e)} → TermLike ev ev' →
    Fwd (fun _ _ => True) (encodeMachines L hr he ms mes xs records now ev)
      (encodeMachines L hr he ms mes xs' records' now' ev')
  | [], .nil, .nil, .nil, _, _, _, _, _, _, _, _ => fwd_ok trivial
  | m :: ms, .cons me mes, .cons x xs, .cons x' xs', _, _, hrec, now, now', _, _, hev => by
    simp only [encodeMachines]
    exact fwd_bind (fwd_encodeMachine hr he m me x x' hrec now now' hev) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
      fwd_bind (fwd_encodeMachines hr he ms mes xs xs' hrec now now' hev) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_encodeStarts (shs : List (PendingShape e)) (ds : List (String × ExternalDeclaredV)) (senv : StepEnv L shs) :
    (ms : List (MachineV r e)) → (mes : PerMachine (MachineEnv L) ms) →
    (sts sts' : PerMachine (fun m => List (StartSlot L m)) ms) → (n n' q q' : Term .int) →
    Fwd (fun _ _ => True) (encodeStarts L shs ds senv ms mes sts n q) (encodeStarts L shs ds senv ms mes sts' n' q')
  | [], .nil, .nil, .nil, _, _, _, _ => fwd_ok trivial
  | m :: ms, .cons me mes, .cons st sts, .cons st' sts', n, n', q, q' => by
    simp only [encodeStarts]
    exact fwd_bind_same fun _ => fwd_bind_same fun _ =>
      fwd_bind (fwd_encodeStarts shs ds senv ms mes sts sts' _ _ _ _) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ _ => fwd_ok trivial

theorem fwd_reactionSlots (shs : List (PendingShape e)) (ds : List (String × ExternalDeclaredV)) (senv : StepEnv L shs)
    (nl dt dU : Nat) (cx cx' : Code L (Ty.reactionContext r)) {evc evc' : Code L e} (hev : Like e evc evc') :
    (xs : List (ReactionV r e)) → (n n' q q' : Term .int) →
    Fwd (fun _ _ => True) (reactionSlots L shs ds senv nl dt dU cx evc xs n q)
      (reactionSlots L shs ds senv nl dt dU cx' evc' xs n' q')
  | [], _, _, _, _ => fwd_ok trivial
  | x :: xs, n, n', q, q' => by
    simp only [reactionSlots]
    refine fwd_bind_eq fun ⟨_, _⟩ h => fwd_bind (closure_self _ h _ _ ⟨trivial, hev, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    exact fwd_bind_same fun _ => fwd_bind (fwd_reactionSlots shs ds senv nl dt dU cx cx' hev xs _ _ _ _)
      fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ _ => fwd_ok trivial

theorem fwd_encodeReactions (shs : List (PendingShape e)) (ds : List (String × ExternalDeclaredV)) (senv : StepEnv L shs)
    (he : e.termCoded = true) (xs : List (ReactionV r e)) (records records' : Term (L.sort r)) (now now' : Term .int)
    {ev ev' : Term (L.sort e)} (hev : TermLike ev ev') (n n' q q' : Term .int) :
    Fwd (fun _ _ => True) (encodeReactions L shs ds senv he xs records now ev n q)
      (encodeReactions L shs ds senv he xs records' now' ev' n' q') := by
  cases xs with
  | nil => exact fwd_ok trivial
  | cons x xs =>
    simp only [encodeReactions, reactionContextT]
    exact fwd_bind (fwd_ctorOf _ _ _ _) fun _ _ _ => fwd_bind_same fun ⟨_, _, _⟩ => fwd_bind_same fun ⟨_, _⟩ =>
      fwd_reactionSlots shs ds senv _ _ _ _ _ (like_ofSorted hev) (x :: xs) _ _ _ _

end

section
variable {L : Layout} {v : ServiceV}

theorem fwd_encodeEvents (shs : List (PendingShape v.event)) (senv : ServiceEnv L v shs)
    {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)} (happ : Like _ apply apply)
    (now now' : Term .int) :
    (S S' : List (Slot [L.sort v.event])) → Forall2 SlotLike S S' → {records records' : Term (L.sort v.records)} →
    TermLike records records' → (xs xs' : PerMachine (fun m => Term (L.sort m.table)) v.machines) →
    (n n' q q' : Term .int) →
    Fwd (fun a b => TermLike a.1.records b.1.records) (encodeEvents L v shs senv apply now S records xs n q)
      (encodeEvents L v shs senv apply now' S' records' xs' n' q')
  | [], [], _, _, _, hrec, _, _, _, _, _, _ => fwd_ok hrec
  | _ :: _, [], h, _, _, _, _, _, _, _, _, _ | [], _ :: _, h, _, _, _, _, _, _, _, _, _ => h.elim
  | (f, y, ()) :: S, (f', y', ()) :: S', ⟨⟨hy, _⟩, hS⟩, _, _, _, xs, xs', n, n', q, q' => by
    simp only [encodeEvents, applyContextT]
    refine fwd_bind (fwd_ctorOf _ _ _ _) fun _ _ _ => ?_
    refine fwd_bind (happ _ _ ⟨trivial, like_ofSorted (termLike_share hy), trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ hr => ?_
    refine fwd_bind (fwd_encodeMachines _ _ _ _ _ _ (termLike_share (termLike_sorted hr)) _ _ (termLike_share hy))
      fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    refine fwd_bind (fwd_encodeStarts _ _ _ _ _ _ _ _ _ _ _) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ _ => ?_
    refine fwd_bind (fwd_encodeReactions _ _ _ _ _ _ _ _ _ (termLike_share hy) _ _ _ _)
      fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ _ => ?_
    exact fwd_bind (fwd_encodeEvents shs senv happ now now' S S' hS (termLike_of_none rfl) _ _ _ _ _ _)
      fun ⟨_, _⟩ ⟨_, _⟩ h => fwd_ok h

theorem fwd_encodeDecide (shs : List (PendingShape v.event)) (senv : ServiceEnv L v shs)
    (x : CommandV v.records v.event v.caller) (hx : x ∈ v.commands) {cc : CommandCode L x} (hcc : CommandLike cc)
    {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)} (happ : Like _ apply apply)
    {ctx ctx' : Code L (Ty.commandContext v.records v.caller x.input)} (hctx : Like _ ctx ctx') (now now' : Term .int)
    {records records' : Term (L.sort v.records)} (hrec : TermLike records records')
    (xs xs' : PerMachine (fun m => Term (L.sort m.table)) v.machines) (n n' q q' : Term .int) :
    Fwd (fun a b => TermLike a.1.after.records b.1.after.records)
      (encodeDecide L v shs senv x hx cc apply ctx now records xs n q)
      (encodeDecide L v shs senv x hx cc apply ctx' now' records' xs' n' q') := by
  unfold encodeDecide
  refine fwd_bind (hcc.decide _ _ ⟨hctx, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  refine fwd_bind (fwd_encodeEvents shs senv happ now now' _ _
    (slotsLike_gateSlots _ _ (slotsLike_slotsOf _ _ _ _ _ _)) hrec xs xs' n n' q q') fun ⟨_, _⟩ ⟨_, _⟩ ho => ?_
  exact fwd_bind (fwd_rulesApply (by exact trivial) hcc.ensures) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok ho

theorem fwd_encodeOwnCommand (shs : List (PendingShape v.event)) (senv : ServiceEnv L v shs)
    (x : CommandV v.records v.event v.caller) (hx : x ∈ v.commands) {cc : CommandCode L x} (hcc : CommandLike cc)
    (N : Found L Ty.nil) (R : Found L (Ty.result Ty.nil x.rejection)) {Γ : List Ty}
    (site : DataSite Γ (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))) {σ σ' : Codes L Γ} (hσ : Likes Γ σ σ')
    {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)} (happ : Like _ apply apply)
    (callers : List (Term (L.sort (Ty.origin v.caller)))) {records records' : Term (L.sort v.records)}
    (hrec : TermLike records records') (now now' fresh fresh' n n' q q' : Term .int)
    (caller : Term (L.sort (Ty.origin v.caller))) {input input' : Term (L.sort x.input)} (hin : TermLike input input')
    (xs xs' : PerMachine (fun m => Term (L.sort m.table)) v.machines) :
    Fwd (fun _ _ => True)
      (encodeOwnCommand L v shs senv x hx cc N R site σ apply callers records now fresh n q caller input xs)
      (encodeOwnCommand L v shs senv x hx cc N R site σ' apply callers records' now' fresh' n' q' caller input' xs') := by
  unfold encodeOwnCommand
  refine fwd_bind (fwd_encodeAdmit _ _ hcc.accepts _ _ hin) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  refine fwd_bind (fwd_encodeDecide shs senv x hx hcc happ trivial now now' hrec xs xs' n n' q q')
    fun ⟨_, _⟩ ⟨_, _⟩ hd => ?_
  refine fwd_bind (fwd_encodeOnAnswer _ site hσ trivial) fun ⟨_, _, _⟩ ⟨_, _, _⟩ hev => ?_
  exact fwd_bind (fwd_encodeEvents shs senv happ _ _ _ _ hev hd _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_encodeOwnQuery (shs : List (PendingShape v.event)) (senv : ServiceEnv L v shs)
    (x : QueryV v.records v.caller) (hx : x ∈ v.queries) {qc : QueryCode L x}
    (hqc : RulesLike qc.accepts ∧ Like _ qc.resolve qc.resolve) {Γ : List Ty}
    (site : DataSite Γ (Ty.fn [x.output] (.list v.event))) {σ σ' : Codes L Γ} (hσ : Likes Γ σ σ')
    {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)} (happ : Like _ apply apply)
    (callers : List (Term (L.sort (Ty.origin v.caller)))) {records records' : Term (L.sort v.records)}
    (hrec : TermLike records records') (now now' n n' q q' : Term .int)
    (caller : Term (L.sort (Ty.origin v.caller))) {input input' : Term (L.sort x.input)} (hin : TermLike input input')
    (xs xs' : PerMachine (fun m => Term (L.sort m.table)) v.machines) :
    Fwd (fun _ _ => True)
      (encodeOwnQuery L v shs senv x hx qc site σ apply callers records now n q caller input xs)
      (encodeOwnQuery L v shs senv x hx qc site σ' apply callers records' now' n' q' caller input' xs') := by
  unfold encodeOwnQuery
  refine fwd_bind (fwd_encodeAdmit _ _ hqc.1 _ _ hin) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  refine fwd_bind (hqc.2 _ _ ⟨trivial, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ hout => ?_
  refine fwd_bind (fwd_encodeOnAnswer _ site hσ hout) fun ⟨_, _, _⟩ ⟨_, _, _⟩ hev => ?_
  exact fwd_bind (fwd_encodeEvents shs senv happ _ _ _ _ hev hrec _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_encodeOwnKind (P : List AnySite) (shs : List (PendingShape v.event)) (senv : ServiceEnv L v shs) (nR : Nat)
    {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)} (happ : Like _ apply apply)
    {records records' : Term (L.sort v.records)} (hrec : TermLike records records')
    (now now' fresh fresh' n n' q q' : Term .int) (eff eff' : Term (.dt senv.dE))
    (xs xs' : PerMachine (fun m => Term (L.sort m.table)) v.machines) (j : Nat) (key : OwnKey)
    (hk : key ∈ L.ownsOf v.event) :
    Fwd (fun _ _ => True) (encodeOwnKind L P v shs senv nR apply records now fresh n q eff xs j key hk)
      (encodeOwnKind L P v shs senv nR apply records' now' fresh' n' q' eff' xs' j key hk) := by
  unfold encodeOwnKind
  refine fwd_bind_same fun sh => ?_
  cases sh with
  | unreached _ => exact fwd_ok trivial
  | command x hx Γ site htys =>
    refine fwd_bind_eq fun ⟨_, _⟩ hcc => fwd_bind_same fun _ => ?_
    exact fwd_bind (fwd_encodeOwnCommand shs senv x hx (commandCode_like hcc) _ _ site
      (likes_tupleCodes _ _ _ _ _ _ _) happ _ hrec _ _ _ _ _ _ _ _ _ (termLike_of_none rfl) xs xs')
      fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial
  | query x hx Γ site htys =>
    refine fwd_bind_eq fun ⟨_, _⟩ hqc => fwd_bind_same fun _ => ?_
    exact fwd_bind (fwd_encodeOwnQuery shs senv x hx (queryCode_like hqc) site
      (likes_tupleCodes _ _ _ _ _ _ _) happ _ hrec _ _ _ _ _ _ _ (termLike_of_none rfl) xs xs')
      fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_encodeOwnStep (P : List AnySite) (live : Option (List SiteId)) (shs : List (PendingShape v.event))
    (senv : ServiceEnv L v shs)
    {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)} (happ : Like _ apply apply)
    {records records' : Term (L.sort v.records)} (hrec : TermLike records records')
    (now now' fresh fresh' n n' q q' : Term .int) (eff eff' : Term (L.sort (.dsl .effect [v.event])))
    (xs xs' : PerMachine (fun m => Term (L.sort m.table)) v.machines) :
    Fwd (fun _ _ => True) (encodeOwnStep L P live v shs senv apply records now fresh n q eff xs)
      (encodeOwnStep L P live v shs senv apply records' now' fresh' n' q' eff' xs') := by
  unfold encodeOwnStep
  refine fwd_bind (fwd_mapM (R := Eq) (R' := fun _ _ => True) (fun k k' hk => ?_) (forall2_refl (fun _ => rfl) _))
    fun _ _ _ => fwd_ok trivial
  subst hk
  exact fwd_bind (fwd_encodeOwnKind P shs senv _ happ hrec _ _ _ _ _ _ _ _ _ _ xs xs' _ _ _) fun _ _ _ =>
    fwd_ok trivial

theorem fwd_encodeSettle (P : List AnySite) (live : Option (List SiteId)) (shs : List (PendingShape v.event))
    (senv : ServiceEnv L v shs)
    {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)} (happ : Like _ apply apply)
    (dflt : Term (L.sort (.dsl .effect [v.event]))) (now now' : Term .int) :
    (fuel k : Nat) → (S S' : List (OwnSlot L v.event)) → (t t' : StepTerms L v shs) →
    TermLike t.done.records t'.done.records →
    Fwd (fun a b => TermLike a.out.terms.done.records b.out.terms.done.records)
      (encodeSettle L P live v shs senv apply dflt now fuel k S t)
      (encodeSettle L P live v shs senv apply dflt now' fuel k S' t')
  | 0, _, _, _, _, _, h => fwd_ok h
  | f + 1, k, S, S', t, t', h => by
    simp only [encodeSettle]
    refine fwd_bind (fwd_encodeOwnStep P live shs senv happ h _ _ _ _ _ _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    exact fwd_bind (fwd_encodeSettle P live shs senv happ dflt now now' f (k + 1) _ _ _ _ (termLike_of_none rfl))
      fun ⟨_, _⟩ ⟨_, _⟩ h' => fwd_ok h'

theorem fwd_encodeInstInvariants {r e : Ty} (m : MachineV r e) (me : MachineEnv L m)
    {inv : RulesCode L (Ty.machineContext r m.key m.state)} (hinv : RulesLike inv) (tbl tbl' : Term (L.sort m.table))
    (records records' : Term (L.sort r)) (now now' : Term .int) :
    Fwd (fun _ _ => True) (encodeInstInvariants L m me inv tbl records now)
      (encodeInstInvariants L m me inv tbl' records' now') := by
  unfold encodeInstInvariants
  refine fwd_bind (fwd_mapM (R := fun _ _ => True) (R' := fun _ _ => True) (fun a b _ => ?_)
    (forall2_true (by simp [instSlotsOf, slotsOf]))) fun _ _ _ => fwd_bind_same fun _ => fwd_ok trivial
  obtain ⟨_, _, _⟩ := a
  obtain ⟨_, _, _⟩ := b
  simp only [instCheckAt, instContextT]
  exact fwd_bind (fwd_ctorOf _ _ _ _) fun _ _ _ => fwd_bind (fwd_rulesApply (by exact trivial) hinv) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
    fwd_ok trivial

theorem fwd_encodeInstChecks {r e : Ty} : (ms : List (MachineV r e)) → (mes : PerMachine (MachineEnv L) ms) →
    (xs xs' : PerMachine (fun m => Term (L.sort m.table)) ms) → (records records' : Term (L.sort r)) →
    (now now' : Term .int) →
    Fwd (fun _ _ => True) (encodeInstChecks L ms mes xs records now) (encodeInstChecks L ms mes xs' records' now')
  | [], .nil, .nil, .nil, _, _, _, _ => fwd_ok trivial
  | m :: ms, .cons me mes, .cons x xs, .cons x' xs', records, records', now, now' => by
    simp only [encodeInstChecks]
    refine fwd_bind_eq fun ⟨_, _⟩ hinv => ?_
    refine fwd_bind (fwd_encodeInstInvariants m me (ruleCodes_like _ _ _ hinv) x x' records records' now now')
      fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    exact fwd_bind (fwd_encodeInstChecks ms mes xs xs' records records' now now') fun ⟨_, _⟩ ⟨_, _⟩ _ =>
      fwd_ok trivial

theorem fwd_instFitsT {r e : Ty} (hr : r.termCoded = true) : (ms : List (MachineV r e)) →
    {records records' : Term (L.sort r)} → TermLike records records' →
    Fwd (fun _ _ => True) (instFitsT L hr ms records) (instFitsT L hr ms records')
  | [], _, _, _ => fwd_ok trivial
  | m :: ms, _, _, h => by
    simp only [instFitsT]
    exact fwd_bind_eq fun ⟨_, _⟩ hic => fwd_bind (closure_self _ hic _ _ ⟨like_ofSorted h, trivial⟩)
      fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_bind (fwd_instFitsT hr ms h) fun _ _ _ => fwd_ok trivial

theorem fwd_encodeFinish (P : List AnySite) (live : Option (List SiteId)) (shs : List (PendingShape v.event))
    (senv : ServiceEnv L v shs)
    {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)} (happ : Like _ apply apply)
    {inv : RulesCode L v.records} (hinv : RulesLike inv) (now now' fresh fresh' : Term .int)
    (pending pending' : Term (L.sort (pendingTable shs))) {o o' : EventsOut L v shs} (ho : TermLike o.records o'.records) :
    Fwd (fun _ _ => True) (encodeFinish L P live v shs senv apply inv now fresh pending o)
      (encodeFinish L P live v shs senv apply inv now' fresh' pending' o') := by
  unfold encodeFinish
  refine fwd_bind (fwd_encodeSettle P live shs senv happ _ now now' _ _ _ _ ⟨.bool false, o, fresh⟩
    ⟨.bool false, o', fresh'⟩ ho) fun ⟨_, _⟩ ⟨_, _⟩ hso => ?_
  refine fwd_bind (R := fun _ _ => True) (by unfold encodePending; exact fwd_bind_same fun _ => fwd_ok trivial)
    fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  refine fwd_bind (R := fun _ _ => True) (by unfold encodeInvariants; exact fwd_rulesApply (like_ofSorted hso) hinv)
    fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  refine fwd_bind (fwd_encodeInstChecks _ _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  exact fwd_bind (fwd_instFitsT _ _ hso) fun _ _ _ => fwd_ok trivial

end

section
variable {L : Layout} {v : ServiceV}

theorem commandEnv_like {x : CommandV v.records v.event v.caller} {ce : CommandEnv L v x} {c : Term .bool}
    (h : CommandEnv.of L v x = .ok (ce, c)) : CommandLike ce.code := by
  obtain ⟨cc, ks⟩ := ce
  exact commandCode_like (CommandEnv.of_ok h).1

theorem queryEnv_like {r c : Ty} {q : QueryV r c} {qe : QueryEnv L q} {k : Term .bool}
    (h : QueryEnv.of L q = .ok (qe, k)) : RulesLike qe.code.accepts ∧ Like _ qe.code.resolve qe.code.resolve := by
  simp only [QueryEnv.of] at h
  obtain ⟨⟨qc, cq⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨ks, -, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  exact queryCode_like h1

theorem fwd_encodeCommand (P : List AnySite) (live : Option (List SiteId)) (shs : List (PendingShape v.event))
    (senv : ServiceEnv L v shs) (x : CommandV v.records v.event v.caller) (hx : x ∈ v.commands)
    {ce : CommandEnv L v x} (hcc : CommandLike ce.code) {fin : ServiceCode L v}
    (hfin : Like _ fin.apply fin.apply ∧ RulesLike fin.invariants) {S S' : SymState L v shs}
    (hS : TermLike S.records S'.records) (caller : Term (L.sort v.caller)) (input : Term (L.sort x.input)) :
    Fwd (fun _ _ => True) (encodeCommand L P live v shs senv x hx ce fin S caller input)
      (encodeCommand L P live v shs senv x hx ce fin S' caller input) := by
  unfold encodeCommand
  refine fwd_bind_same fun ⟨_, _⟩ => ?_
  refine fwd_bind (fwd_encodeDecide shs senv x hx hcc hfin.1 trivial _ _ hS _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ hd => ?_
  exact fwd_bind (fwd_encodeFinish P live shs senv hfin.1 hfin.2 _ _ _ _ _ _ hd) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
    fwd_ok trivial

theorem fwd_encodeQuery {c : Ty} (O : Found L (Ty.origin c)) (q : QueryV v.records c)
    (C : Found L (Ty.queryContext v.records c q.input)) (hq : q.input.termCoded = true ∧ q.output.termCoded = true)
    {qe : QueryEnv L q} (hqe : RulesLike qe.code.accepts ∧ Like _ qe.code.resolve qe.code.resolve)
    {shs : List (PendingShape v.event)} (S S' : SymState L v shs) (caller : Term (L.sort c))
    (input : Term (L.sort q.input)) :
    Fwd (fun _ _ => True) (encodeQuery L O q C hq qe S caller input) (encodeQuery L O q C hq qe S' caller input) := by
  unfold encodeQuery
  exact fwd_bind_same fun ⟨_, _⟩ => fwd_bind (hqe.2 _ _ ⟨trivial, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_ensuresTerm {e : Ty} (sh : PendingShape e) (hi : sh.input.termCoded = true)
    (E : Found L (.tuple sh.ensuresΓ)) (de k : Nat) (entry entry' : Term (.dt de))
    {vc vc' : Code L (answerTy sh.output sh.rejection)} (hvc : Like _ vc vc') :
    Fwd (fun _ _ => True) (ensuresTerm L sh hi E de k entry vc) (ensuresTerm L sh hi E de k entry' vc') := by
  unfold ensuresTerm
  split
  · exact fwd_ok trivial
  · exact fwd_bind (Source.code_like _ (likes_tupleCodes _ _ _ _ _ _ _)) fun ⟨_, _⟩ ⟨_, _⟩ ho =>
      fwd_bind (ho _ _ ⟨like_ofSorted (termLike_of_none rfl), hvc, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_encodeAnswer (P : List AnySite) (live : Option (List SiteId)) (shs : List (PendingShape v.event)) (k : Nat)
    (sh : PendingShape v.event) (hm : sh ∈ shs) (hsh : sh.input.termCoded = true ∧ sh.output.termCoded = true)
    (senv : ServiceEnv L v shs) (j : Fin senv.nT) {fin : ServiceCode L v}
    (hfin : Like _ fin.apply fin.apply ∧ RulesLike fin.invariants) {S S' : SymState L v shs}
    (hS : TermLike S.records S'.records) (to : Term .int) (value : Term (L.sort (answerTy sh.output sh.rejection))) :
    Fwd (fun _ _ => True) (encodeAnswer L P live shs k sh hm hsh senv j fin S to value)
      (encodeAnswer L P live shs k sh hm hsh senv j fin S' to value) := by
  unfold encodeAnswer
  refine fwd_bind (fwd_encodeOnAnswer _ _ (likes_tupleCodes _ _ _ _ _ _ _) (like_ofSorted (termLike_refl _)))
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ hev => ?_
  refine fwd_bind (fwd_ensuresTerm _ _ _ _ _ _ _ (like_ofSorted (termLike_refl _))) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  refine fwd_bind (fwd_encodeEvents shs senv hfin.1 _ _ _ _ hev hS _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ ho => ?_
  exact fwd_bind (fwd_encodeFinish P live shs senv hfin.1 hfin.2 _ _ _ _ _ _ ho) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
    fwd_ok trivial

theorem fwd_encodeEvent (P : List AnySite) (live : Option (List SiteId)) (shs : List (PendingShape v.event))
    (senv : ServiceEnv L v shs) {fin : ServiceCode L v}
    (hfin : Like _ fin.apply fin.apply ∧ RulesLike fin.invariants) {i : Fin v.subscriptions.length}
    (w : Code L (Ty.fn [(v.subscriptions.get i).event] v.event)) {S S' : SymState L v shs}
    (hS : TermLike S.records S'.records) (value : Term (L.sort (v.subscriptions.get i).event)) :
    Fwd (fun _ _ => True) (encodeEvent L P live v shs senv fin w S value) (encodeEvent L P live v shs senv fin w S' value) := by
  unfold encodeEvent
  refine fwd_bind_same fun ⟨_, _⟩ => ?_
  refine fwd_bind (fwd_encodeEvents shs senv hfin.1 _ _ [(.bool true, _, ())] [(.bool true, _, ())]
    ⟨⟨termLike_refl _, trivial⟩, trivial⟩ hS _ _ _ _ _ _)
    fun ⟨_, _⟩ ⟨_, _⟩ ho => ?_
  exact fwd_bind (fwd_encodeFinish P live shs senv hfin.1 hfin.2 _ _ _ _ _ _ ho) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
    fwd_ok trivial

end

section
variable {L : Layout} {r e : Ty}

def SameLens {β : MachineV r e → Type} : {ms : List (MachineV r e)} → PerMachine (fun m => List (β m)) ms →
    PerMachine (fun m => List (β m)) ms → Prop
  | [], .nil, .nil => True
  | _ :: _, .cons a as, .cons b bs => a.length = b.length ∧ SameLens as bs

theorem fwd_encodeTimers (m : MachineV r e) (me : MachineEnv L m) {tc : Code L _} (htc : Like _ tc tc)
    (tbl tbl' : Term (L.sort m.table)) (records records' : Term (L.sort r)) :
    Fwd (fun a b => a.1.length = b.1.length) (encodeTimers L m me tc tbl records) (encodeTimers L m me tc tbl' records') := by
  unfold encodeTimers
  refine fwd_bind (fwd_mapM (R := fun _ _ => True) (R' := fun _ _ => True) (fun a b _ => ?_)
    (forall2_true (by simp [instSlotsOf, slotsOf]))) fun _ _ h => fwd_ok (by simpa using forall2_length h)
  obtain ⟨_, _, _⟩ := a
  obtain ⟨_, _, _⟩ := b
  simp only [timerSlot, timerContextT]
  exact fwd_bind (fwd_ctorOf _ _ _ _) fun _ _ _ => fwd_bind (htc _ _ ⟨trivial, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
    fwd_ok trivial

theorem fwd_timersAll : (ms : List (MachineV r e)) → (mes : PerMachine (MachineEnv L) ms) →
    (xs xs' : PerMachine (fun m => Term (L.sort m.table)) ms) → (records records' : Term (L.sort r)) →
    Fwd (fun a b => SameLens a.1 b.1) (timersAll L ms mes xs records) (timersAll L ms mes xs' records')
  | [], .nil, .nil, .nil, _, _ => fwd_ok trivial
  | m :: ms, .cons me mes, .cons x xs, .cons x' xs', records, records' => by
    simp only [timersAll]
    refine fwd_bind_eq fun ⟨_, _⟩ htc => ?_
    exact fwd_bind (fwd_encodeTimers m me (timerCode_like htc) x x' records records') fun ⟨_, _⟩ ⟨_, _⟩ h1 =>
      fwd_bind (fwd_timersAll ms mes xs xs' records records') fun ⟨_, _⟩ ⟨_, _⟩ h2 => fwd_ok ⟨h1, h2⟩

theorem fwd_encodeFire (m : MachineV r e) (me : MachineEnv L m) {fx : Code L _} (hfx : Like _ fx fx)
    {St St' : List (InstanceSlot L m × Term (L.sort (Ty.option (Ty.timer m.state))))} (hSt : St.length = St'.length)
    (kc? : Option (Code L m.key)) (records records' : Term (L.sort r)) (now now' : Term .int) :
    Fwd (fun _ _ => True) (encodeFire L m me fx St kc? records now) (encodeFire L m me fx St' kc? records' now') := by
  unfold encodeFire
  refine fwd_bind_same fun ⟨_, _⟩ => fwd_bind (fwd_mapM (R := fun _ _ => True) (R' := fun _ _ => True)
    (fun a b _ => ?_) (forall2_true hSt)) fun _ _ _ => fwd_ok trivial
  obtain ⟨⟨_, _, _⟩, _⟩ := a
  obtain ⟨⟨_, _, _⟩, _⟩ := b
  simp only [fireAt, instContextT]
  refine fwd_bind (R := fun _ _ => True) ?_ fun _ _ _ => fwd_bind (fwd_ctorOf _ _ _ _) fun _ _ _ =>
    fwd_bind (hfx _ _ ⟨trivial, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial
  unfold firesT
  split
  · exact fwd_ok trivial
  · exact fwd_bind (fwd_eqCode_tc me.key _ _ _ _) fun _ _ _ => fwd_ok trivial

theorem fwd_encodeFires : (ms : List (MachineV r e)) → (mes : PerMachine (MachineEnv L) ms) →
    (tmss tmss' : PerMachine (fun m => List (InstanceSlot L m × Term (L.sort (Ty.option (Ty.timer m.state))))) ms) →
    SameLens tmss tmss' → (tm : Option ((j : Fin ms.length) × Term (L.sort (ms.get j).key))) →
    (records records' : Term (L.sort r)) → (now now' : Term .int) →
    Fwd (fun _ _ => True) (encodeFires L ms mes tmss tm records now) (encodeFires L ms mes tmss' tm records' now')
  | [], .nil, .nil, .nil, _, _, _, _, _, _ => fwd_ok trivial
  | m :: ms, .cons me mes, .cons St tmss, .cons St' tmss', ⟨hl, hs⟩, tm, records, records', now, now' => by
    simp only [encodeFires]
    refine fwd_bind_eq fun ⟨_, _⟩ hfx => ?_
    exact fwd_bind (fwd_encodeFire m me (closure_self _ hfx) hl _ records records' now now') fun ⟨_, _⟩ ⟨_, _⟩ _ =>
      fwd_bind (fwd_encodeFires ms mes tmss tmss' hs _ records records' now now') fun ⟨_, _⟩ ⟨_, _⟩ _ =>
        fwd_ok trivial

theorem fwd_roundStarts (shs : List (PendingShape e)) (ds : List (String × ExternalDeclaredV)) (senv : StepEnv L shs) :
    (ms : List (MachineV r e)) → (mes : PerMachine (MachineEnv L) ms) →
    (sts sts' : PerMachine (fun m => List (StartSlot L m)) ms) → (nid nid' q q' : Term .int) →
    Fwd (fun _ _ => True) (roundStarts L shs ds senv ms mes sts nid q) (roundStarts L shs ds senv ms mes sts' nid' q')
  | [], .nil, .nil, .nil, _, _, _, _ => fwd_ok trivial
  | m :: ms, .cons me mes, .cons st sts, .cons st' sts', nid, nid', q, q' => by
    simp only [roundStarts]
    exact fwd_bind_same fun _ => fwd_bind (fwd_roundStarts shs ds senv ms mes sts sts' _ _ _ _) fun _ _ _ =>
      fwd_ok trivial

end

section
variable {L : Layout} {v : ServiceV}

theorem fwd_encodeClock (P : List AnySite) (live : Option (List SiteId)) (shs : List (PendingShape v.event))
    (senv : ServiceEnv L v shs) {fin : ServiceCode L v}
    (hfin : Like _ fin.apply fin.apply ∧ RulesLike fin.invariants) {S S' : SymState L v shs}
    (hS : TermLike S.records S'.records) (time : Term .int)
    (tm : Option ((j : Fin v.machines.length) × Term (L.sort (v.machines.get j).key))) :
    Fwd (fun _ _ => True) (encodeClock L P live v shs senv fin S time tm) (encodeClock L P live v shs senv fin S' time tm) := by
  unfold encodeClock
  refine fwd_bind (fwd_timersAll _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ hl => ?_
  refine fwd_bind (fwd_encodeFires _ _ _ _ hl _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  refine fwd_bind (fwd_roundStarts _ _ _ _ _ _ _ _ _ _ _) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ _ => ?_
  exact fwd_bind (fwd_encodeFinish (o := ⟨S.records, _, _, _, _, _, _⟩) (o' := ⟨S'.records, _, _, _, _, _, _⟩)
    P live shs senv hfin.1 hfin.2 _ _ _ _ _ _ hS) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

/-- A step's encoding has terms at a state wherever it has them at another whose records are alike: its gaps are a
function of the input, not of the state. -/
theorem encodeStep_like (P : List AnySite) (senv : ServiceEnv L v (shapes v)) {S S' : SymState L v (shapes v)}
    (hS : TermLike S.records S'.records) (inp : SymInput L v (shapes v) senv.nT) :
    Fwd (fun _ _ => True) (encodeStep L P v senv S inp) (encodeStep L P v senv S' inp) := by
  unfold encodeStep
  refine fwd_bind_eq fun fin hfin => ?_
  have hf := serviceCode_like hfin
  cases inp with
  | command i caller input =>
    refine fwd_bind_eq fun ⟨_, _⟩ hce => ?_
    exact fwd_bind (fwd_encodeCommand P _ _ senv _ _ (commandEnv_like hce) hf hS caller input) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
      fwd_bind_same fun _ => fwd_ok trivial
  | query i caller input =>
    refine fwd_bind_eq fun ⟨_, _⟩ hqe => ?_
    exact fwd_bind (fwd_encodeQuery _ _ _ _ (queryEnv_like hqe) S S' caller input) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
      fwd_ok trivial
  | answer k j to value =>
    exact fwd_bind (fwd_encodeAnswer P _ _ _ _ _ _ senv j hf hS to value) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
      fwd_bind_same fun _ => fwd_ok trivial
  | unmatched t to value => exact fwd_ok trivial
  | event i value =>
    refine fwd_bind_same fun ⟨_, _⟩ => ?_
    exact fwd_bind (fwd_encodeEvent P _ _ senv hf _ hS value) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
      fwd_bind_same fun _ => fwd_ok trivial
  | clock time tm =>
    exact fwd_bind (fwd_encodeClock P _ _ senv hf hS time tm) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
      fwd_bind_same fun _ => fwd_ok trivial

end

end Tazuna.Smt
