import Tazuna.Smt.Step
import Tazuna.Smt.Like

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {ε α γ δ : Type}

theorem fwd_bind_eq {R' : γ → δ → Prop} {x : Except ε α} {f : α → Except ε γ} {g : α → Except ε δ}
    (hf : ∀ a, x = .ok a → Fwd R' (f a) (g a)) : Fwd R' (x >>= f) (x >>= g) := by
  cases x with
  | error _ => rfl
  | ok a => exact hf a rfl

end

section
variable {L : Layout} {P : List (AnySite T)}

def RulesLike {t : Ty} (rc : RulesCode L t) : Prop := ∀ x ∈ rc, Like (.fn [t] .bool) x.2 x.2

theorem like_self_of {t : Ty} {x : Except EncodeGap (Code L t × Term .bool)} (h : Fwd (EncLike t) x x)
    {c : Code L t} {k : Term .bool} (hx : x = .ok (c, k)) : Like t c c := by
  obtain ⟨b, hb, hl⟩ := fwd_ok_of h hx
  rw [hx] at hb
  cases hb
  exact hl

theorem closure_self {t : Ty} (f : Closure T t) {c : Code L t} {k : Term .bool} (h : f.code L = .ok (c, k)) :
    Like t c c :=
  like_self_of (Closure.code_like f) h

theorem fwd_rulesApply {t : Ty} {x x' : Code L t} (hx : Like t x x') :
    {rc : RulesCode L t} → RulesLike rc → Fwd (fun _ _ => True) (rc.apply x) (rc.apply x')
  | [], _ => fwd_ok trivial
  | (_, _) :: _, hrc => by
    simp only [RulesCode.apply]
    exact fwd_bind (hrc _ List.mem_cons_self _ _ ⟨hx, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
      fwd_bind (fwd_rulesApply hx fun y hy => hrc y (List.mem_cons_of_mem _ hy)) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
        fwd_ok trivial

theorem ruleCodes_like {t : Ty} : (rs : List (RuleV T t)) → ∀ rc k, RuleV.codes L rs = .ok (rc, k) → RulesLike rc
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

theorem serviceCode_like {v : ServiceV T} {fin : ServiceCode L v} (h : ServiceCode.of L v = .ok fin) :
    Like _ fin.apply fin.apply ∧ RulesLike fin.invariants := by
  obtain ⟨h1, h2⟩ := ServiceCode.of_ok h
  exact ⟨closure_self _ h1, ruleCodes_like _ _ _ h2⟩

structure CommandLike {d e : Ty} {s : Side} {x : CommandEntry T d e s} (cc : CommandCode L x) : Prop where
  validates : RulesLike cc.validates
  decide : Like _ cc.decide cc.decide
  ensures : RulesLike cc.ensures

theorem commandCode_like {d e : Ty} {s : Side} {x : CommandEntry T d e s} {cc : CommandCode L x} {k : Term .bool}
    (h : CommandCode.of L x = .ok (cc, k)) : CommandLike cc := by
  simp only [CommandCode.of] at h
  obtain ⟨⟨a, c1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨⟨dx, c2⟩, h2, h⟩ := bind_ok.1 h
  obtain ⟨⟨n, c3⟩, h3, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  exact ⟨ruleCodes_like _ _ _ h1, closure_self _ h2, ruleCodes_like _ _ _ h3⟩

theorem queryCode_like {d : Ty} {s : Side} {q : QueryEntry T d s} {qc : QueryCode L q} {k : Term .bool}
    (h : QueryCode.of L q = .ok (qc, k)) : RulesLike qc.validates ∧ Like _ qc.resolve qc.resolve := by
  simp only [QueryCode.of] at h
  obtain ⟨⟨a, c1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨⟨dx, c2⟩, h2, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  exact ⟨ruleCodes_like _ _ _ h1, closure_self _ h2⟩

theorem reactCode_like {d e : Ty} {m : MachineV T d e} {rc : ReactCode L m} {k : Term .bool}
    (h : ReactCode.of L m = .ok (rc, k)) :
    Like _ rc.instances rc.instances ∧ Like _ rc.on rc.on ∧ Like _ rc.entry rc.entry := by
  simp only [ReactCode.of] at h
  obtain ⟨⟨a, c1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨⟨o, c2⟩, h2, h⟩ := bind_ok.1 h
  obtain ⟨⟨x, c3⟩, h3, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  exact ⟨closure_self _ h1, closure_self _ h2, closure_self _ h3⟩

theorem timerCode_like {d e : Ty} {m : MachineV T d e} {tc : Code L _} {k : Term .bool}
    (h : m.timerCode L = .ok (tc, k)) : Like _ tc tc := by
  unfold MachineV.timerCode at h
  split at h
  · exact closure_self _ h
  · obtain ⟨F, -, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    exact fun _ _ _ => fwd_ok trivial

theorem likes_tupleCodes (d : Nat) (x x' : Term (.dt d)) : (Γ : List Ty) → (hd : Ty.isStructureFrees T Γ = true) →
    (hf : Ty.holdsFns T Γ = false) → (i : Nat) → Likes Γ (tupleCodes (L := L) d Γ hd hf x i) (tupleCodes d Γ hd hf x' i)
  | [], _, _, _ => trivial
  | _ :: Γ, _, _, i => ⟨like_ofSorted, likes_tupleCodes d x x' Γ _ _ (i + 1)⟩

theorem fwd_encodeOwnAdmit {i : Ty} (hi : i.termCoded = true) {validates : RulesCode L i}
    (ha : RulesLike validates) (payload payload' : Term (L.sort i)) :
    Fwd (fun _ _ => True) (encodeOwnAdmit L hi validates payload) (encodeOwnAdmit L hi validates payload') := by
  unfold encodeOwnAdmit
  exact fwd_bind (fwd_rulesApply like_ofSorted ha) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_encodeOnResponse {e t : Ty} {Γ : List Ty} (EL : FoundColl L T (.list e) [e])
    (site : StructureFreeSite T Γ (Ty.fn [t] (.list e))) {σ σ' : Codes L Γ} (hσ : Likes Γ σ σ') {ans ans' : Code L t}
    (ha : Like t ans ans') :
    Fwd (fun a b => a.1.length = b.1.length) (encodeOnResponse L EL site σ ans) (encodeOnResponse L EL site σ' ans') := by
  unfold encodeOnResponse
  exact fwd_bind (Site.code_like site.toSite hσ) fun ⟨_, _⟩ ⟨_, _⟩ hoa =>
    fwd_bind (hoa _ _ ⟨ha, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok (slotsOf_length _ _ _ _ _ _)

end

section
variable {L : Layout} {P : List (AnySite T)} {d e : Ty}

theorem fwd_hitAt (m : MachineV T d e) (hk : m.key.termCoded = true) (kc kc' : Code L m.key) (sl sl' : InstanceSlot L m) :
    Fwd (fun _ _ => True) (hitAt L m hk kc sl) (hitAt L m hk kc' sl') := by
  obtain ⟨_, _, _⟩ := sl
  obtain ⟨_, _, _⟩ := sl'
  simp only [hitAt]
  exact fwd_bind fwd_eqCode fun _ _ _ => fwd_ok trivial

theorem fwd_firstSlots (t : Ty) (ht : t.termCoded = true) : (S S' : List (Slot [L.sort t])) →
    S.length = S'.length → (prev prev' : List (Slot [L.sort t])) → prev.length = prev'.length →
    Fwd (fun a b => a.length = b.length) (firstSlots L T t ht prev S) (firstSlots L T t ht prev' S')
  | [], [], _, _, _, _ => fwd_ok rfl
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => by simp at h
  | (f, x, ()) :: S, (f', x', ()) :: S', h, prev, prev', hp => by
    simp only [firstSlots]
    refine fwd_bind (fwd_mapM (R := fun _ _ => True) (R' := fun _ _ => True) (fun a b _ => ?_) (forall2_true hp))
      fun _ _ _ => ?_
    · obtain ⟨_, _, _⟩ := a
      obtain ⟨_, _, _⟩ := b
      exact fwd_bind fwd_eqCode fun _ _ _ => fwd_ok trivial
    · exact fwd_bind (fwd_firstSlots t ht S S' (by simpa using h) _ _ (by simp [hp])) fun _ _ hl =>
        fwd_ok (by simp [hl])

theorem fwd_reactAt (m : MachineV T d e) (hk : m.key.termCoded = true) {rc : ReactCode L m}
    (hon : Like _ rc.on rc.on) (hfx : Like _ rc.entry rc.entry) (N : Found L (Ty.next m.state))
    {So So' : List (InstanceSlot L m)} (hSo : So.length = So'.length) (init dflt : Term (L.sort m.state))
    (nilT : Term (L.sort (.list (.dsl .request [e])))) {data data' : Term (L.sort d)} {now now' : Term .int}
    {evc evc' : Code L e} (hev : Like e evc evc') (p p' : Slot [L.sort m.key] × Term .bool) :
    Fwd (fun _ _ => True) (reactAt L m hk rc N So init dflt nilT data now evc p)
      (reactAt L m hk rc N So' init dflt nilT data' now' evc' p') := by
  obtain ⟨⟨_, _, _⟩, _⟩ := p
  obtain ⟨⟨_, _, _⟩, _⟩ := p'
  simp only [reactAt, instContextT]
  refine fwd_bind (fwd_mapM (R := fun _ _ => True) (R' := fun _ _ => True) (fun a b _ => fwd_hitAt m hk _ _ a b)
    (forall2_true hSo)) fun _ _ _ => ?_
  refine fwd_bind (fwd_ctorOf _ _ _ _) fun _ _ _ => fwd_bind (hon _ _ ⟨trivial, hev, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  exact fwd_bind (fwd_ctorOf _ _ _ _) fun _ _ _ => fwd_bind (hfx _ _ ⟨trivial, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
    fwd_ok trivial

theorem fwd_encodeReact (hd : d.termCoded = true) (he : e.termCoded = true) (m : MachineV T d e) (me : MachineEnv L m)
    {rc : ReactCode L m} (hrc : Like _ rc.instances rc.instances ∧ Like _ rc.on rc.on ∧ Like _ rc.entry rc.entry)
    (tbl tbl' : Term (L.sort m.table)) (data data' : Term (L.sort d))
    (now now' : Term .int) (ev ev' : Term (L.sort e)) :
    Fwd (fun _ _ => True) (encodeReact L hd he m me rc tbl data now ev)
      (encodeReact L hd he m me rc tbl' data' now' ev') := by
  unfold encodeReact
  refine fwd_bind_same fun ⟨_, _⟩ => fwd_bind (hrc.1 _ _ ⟨like_ofSorted, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  refine fwd_bind_same fun _ => ?_
  refine fwd_bind (fwd_firstSlots _ _ _ _ (by simp [slotsOf]) _ _ rfl) fun _ _ hl => ?_
  refine fwd_bind (fwd_mapM (R := fun _ _ => True) (R' := fun _ _ => True)
    (fun a b _ => fwd_reactAt m me.key hrc.2.1 hrc.2.2 me.next (by simp [instSlotsOf, slotsOf]) _ _ _
      like_ofSorted a b) (forall2_true (by simp [List.length_zip, slotsOf, hl]))) fun _ _ _ => ?_
  exact fwd_ok trivial

theorem fwd_encodeMachine (hd : d.termCoded = true) (he : e.termCoded = true) (m : MachineV T d e) (me : MachineEnv L m)
    (tbl tbl' : Term (L.sort m.table)) (data data' : Term (L.sort d))
    (now now' : Term .int) (ev ev' : Term (L.sort e)) :
    Fwd (fun _ _ => True) (encodeMachine L hd he m me tbl data now ev)
      (encodeMachine L hd he m me tbl' data' now' ev') := by
  unfold encodeMachine
  exact fwd_bind_eq fun ⟨_, _⟩ h => fwd_bind (fwd_encodeReact hd he m me (reactCode_like (me.code.react.2 ▸ h)) _ _ _ _ _ _ _ _)
    fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_encodeMachines (hd : d.termCoded = true) (he : e.termCoded = true) :
    (ms : List (MachineV T d e)) → (mes : PerMachine (MachineEnv L) ms) →
    (xs xs' : PerMachine (fun m => Term (L.sort m.table)) ms) → (data data' : Term (L.sort d)) →
    (now now' : Term .int) → (ev ev' : Term (L.sort e)) →
    Fwd (fun _ _ => True) (encodeMachines L hd he ms mes xs data now ev)
      (encodeMachines L hd he ms mes xs' data' now' ev')
  | [], .nil, .nil, .nil, _, _, _, _, _, _ => fwd_ok trivial
  | m :: ms, .cons me mes, .cons x xs, .cons x' xs', data, data', now, now', ev, ev' => by
    simp only [encodeMachines]
    exact fwd_bind (fwd_encodeMachine hd he m me x x' data data' now now' ev ev') fun ⟨_, _⟩ ⟨_, _⟩ _ =>
      fwd_bind (fwd_encodeMachines hd he ms mes xs xs' data data' now now' ev ev') fun ⟨_, _⟩ ⟨_, _⟩ _ =>
        fwd_ok trivial

theorem fwd_encodeStarts {v : ServiceV T} (lf : LayoutFacts v) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L v.event ds) (senv : StepEnv L lf) :
    (ms : List (MachineV T d v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (sts sts' : PerMachine (fun m => List (StartSlot L m)) ms) → (n n' q q' : Term .int) →
    Fwd (fun _ _ => True) (encodeStarts L lf os senv ms mes sts n q) (encodeStarts L lf os senv ms mes sts' n' q')
  | [], .nil, .nil, .nil, _, _, _, _ => fwd_ok trivial
  | m :: ms, .cons me mes, .cons st sts, .cons st' sts', n, n', q, q' => by
    simp only [encodeStarts]
    exact fwd_bind_same fun _ =>
      fwd_bind (fwd_encodeStarts lf os senv ms mes sts sts' _ _ _ _) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ _ => fwd_ok trivial

theorem fwd_reactionSlots {v : ServiceV T} (lf : LayoutFacts v) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L v.event ds) (senv : StepEnv L lf)
    (nl dt dU : Nat) (cx cx' : Code L (Ty.reactionContext d)) {evc evc' : Code L v.event} (hev : Like v.event evc evc') :
    (xs : List (ReactionV T d v.event)) → (rcs : PerItem (fun x : ReactionV T d v.event => Memo (x.react.code L)) xs) →
    (n n' q q' : Term .int) →
    Fwd (fun _ _ => True) (reactionSlots L lf os senv nl dt dU cx evc xs rcs n q)
      (reactionSlots L lf os senv nl dt dU cx' evc' xs rcs n' q')
  | [], .nil, _, _, _, _ => fwd_ok trivial
  | x :: xs, .cons rc rcs, n, n', q, q' => by
    simp only [reactionSlots]
    refine fwd_bind_eq fun ⟨_, _⟩ h => fwd_bind (closure_self _ (show x.react.code L = _ from rc.2 ▸ h) _ _ ⟨trivial, hev, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    exact fwd_bind (fwd_reactionSlots lf os senv nl dt dU cx cx' hev xs rcs _ _ _ _)
      fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ _ => fwd_ok trivial

theorem fwd_encodeReactions {v : ServiceV T} (lf : LayoutFacts v) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L v.event ds) (senv : StepEnv L lf)
    (he : v.event.termCoded = true) (xs : List (ReactionV T d v.event))
    (rcs : PerItem (fun x : ReactionV T d v.event => Memo (x.react.code L)) xs) (data data' : Term (L.sort d)) (now now' : Term .int)
    (ev ev' : Term (L.sort v.event)) (n n' q q' : Term .int) :
    Fwd (fun _ _ => True) (encodeReactions L lf os senv he xs rcs data now ev n q)
      (encodeReactions L lf os senv he xs rcs data' now' ev' n' q') := by
  cases xs with
  | nil => cases rcs; exact fwd_ok trivial
  | cons x xs =>
    simp only [encodeReactions, reactionContextT]
    exact fwd_bind (fwd_ctorOf _ _ _ _) fun _ _ _ => fwd_bind_same fun ⟨_, _, _⟩ => fwd_bind_same fun ⟨_, _⟩ =>
      fwd_reactionSlots lf os senv _ _ _ _ _ like_ofSorted (x :: xs) rcs _ _ _ _

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

theorem fwd_encodeEvents {v : ServiceV T} (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)} (happ : Like _ apply apply)
    (now now' : Term .int) :
    (S S' : List (Slot [L.sort v.event])) → S.length = S'.length → (data data' : Term (L.sort v.data)) →
    (xs xs' : PerMachine (fun m => Term (L.sort m.table)) v.machines) → (n n' q q' : Term .int) →
    Fwd (fun _ _ => True) (encodeEvents L v lf senv apply now S data xs n q)
      (encodeEvents L v lf senv apply now' S' data' xs' n' q')
  | [], [], _, _, _, _, _, _, _, _, _ => fwd_ok trivial
  | _ :: _, [], h, _, _, _, _, _, _, _, _ | [], _ :: _, h, _, _, _, _, _, _, _, _ => by simp at h
  | (f, y, ()) :: S, (f', y', ()) :: S', h, _, _, xs, xs', n, n', q, q' => by
    simp only [encodeEvents, applyContextT]
    refine fwd_bind (fwd_ctorOf _ _ _ _) fun _ _ _ => ?_
    refine fwd_bind (happ _ _ ⟨trivial, like_ofSorted, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    refine fwd_bind (fwd_encodeMachines _ _ _ _ _ _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    refine fwd_bind (fwd_encodeStarts _ _ _ _ _ _ _ _ _ _ _) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ _ => ?_
    refine fwd_bind (fwd_encodeReactions _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ _ => ?_
    exact fwd_bind (fwd_encodeEvents lf senv happ now now' S S' (by simpa using h) _ _ _ _ _ _ _ _) fun _ _ _ =>
      fwd_ok trivial

/-- `events'` has terms wherever `events` has, for any terms and any slots as many as the other's. -/
def EventsLike {v : ServiceV T} {lf : LayoutFacts v} (events events' : EventsFn L v lf) : Prop :=
  ∀ now now' (S S' : List (Slot [L.sort v.event])), S.length = S'.length → ∀ data data' xs xs' n n' q q',
    Fwd (fun _ _ => True) (events now S data xs n q) (events' now' S' data' xs' n' q')

theorem eventsLike_encodeEvents {v : ServiceV T} (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)} (happ : Like _ apply apply) :
    EventsLike (encodeEvents L v lf senv apply) (encodeEvents L v lf senv apply) :=
  fun now now' S S' h => fwd_encodeEvents lf senv happ now now' S S' h

theorem fwd_encodeDecideWith {v : ServiceV T} (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    {events events' : EventsFn L v lf} (hevs : EventsLike events events') {side : Side}
    (x : CommandEntry T v.data v.event side) {cc : CommandCode L x} (hcc : CommandLike cc)
    (D : Found L (Ty.result (.list v.event) x.rejection)) (A : Found L (side.after v.data x.payload))
    {ctx ctx' : Code L (side.commandContext v.data x.payload)} (hctx : Like _ ctx ctx') (now now' : Term .int)
    (data data' : Term (L.sort v.data))
    (xs xs' : PerMachine (fun m => Term (L.sort m.table)) v.machines) (n n' q q' : Term .int) :
    Fwd (fun _ _ => True)
      (encodeDecideWith L v lf senv events x cc D A ctx now data xs n q)
      (encodeDecideWith L v lf senv events' x cc D A ctx' now' data' xs' n' q') := by
  unfold encodeDecideWith
  refine fwd_bind (hcc.decide _ _ ⟨hctx, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  refine fwd_bind (hevs now now' _ _ (by simp [gateSlots, slotsOf]) data data' xs xs' n n' q q')
    fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  exact fwd_bind (fwd_rulesApply (by cases side <;> exact trivial) hcc.ensures) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_encodeOwnCommand {v : ServiceV T} (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    (x : OwnCommandV T v.data v.event) (hx : x ∈ v.ownCommands) {cc : CommandCode L x} (hcc : CommandLike cc)
    (N : Found L Ty.nil) (R : Found L (Ty.result Ty.nil x.rejection)) {Γ : List Ty}
    (site : StructureFreeSite T Γ (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))) {σ σ' : Codes L Γ} (hσ : Likes Γ σ σ')
    {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)} (happ : Like _ apply apply)
    (data data' : Term (L.sort v.data))
    (now now' fresh fresh' n n' q q' : Term .int)
    (payload payload' : Term (L.sort x.payload))
    (xs xs' : PerMachine (fun m => Term (L.sort m.table)) v.machines) :
    Fwd (fun _ _ => True)
      (encodeOwnCommand L v lf senv x hx cc N R site σ apply data now fresh n q payload xs)
      (encodeOwnCommand L v lf senv x hx cc N R site σ' apply data' now' fresh' n' q' payload' xs') := by
  unfold encodeOwnCommand
  refine fwd_bind (fwd_encodeOwnAdmit _ hcc.validates _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  refine fwd_bind (fwd_encodeDecideWith lf senv (eventsLike_encodeEvents lf senv happ) x hcc _ _ trivial now now'
    data data' xs xs' n n' q q')
    fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  refine fwd_bind (fwd_encodeOnResponse _ site hσ trivial) fun ⟨_, _, _⟩ ⟨_, _, _⟩ hev => ?_
  exact fwd_bind (fwd_encodeEvents lf senv happ _ _ _ _ hev _ _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_encodeOwnQuery {v : ServiceV T} (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    (x : OwnQueryV T v.data) (hx : x ∈ v.ownQueries) {qc : QueryCode L x}
    (hqc : RulesLike qc.validates ∧ Like _ qc.resolve qc.resolve) {Γ : List Ty}
    (site : StructureFreeSite T Γ (Ty.fn [x.result] (.list v.event))) {σ σ' : Codes L Γ} (hσ : Likes Γ σ σ')
    {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)} (happ : Like _ apply apply)
    (data data' : Term (L.sort v.data))
    (now now' n n' q q' : Term .int)
    (payload payload' : Term (L.sort x.payload))
    (xs xs' : PerMachine (fun m => Term (L.sort m.table)) v.machines) :
    Fwd (fun _ _ => True)
      (encodeOwnQuery L v lf senv x hx qc site σ apply data now n q payload xs)
      (encodeOwnQuery L v lf senv x hx qc site σ' apply data' now' n' q' payload' xs') := by
  unfold encodeOwnQuery
  refine fwd_bind (fwd_encodeOwnAdmit _ hqc.1 _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  refine fwd_bind (hqc.2 _ _ ⟨trivial, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ hout => ?_
  refine fwd_bind (fwd_encodeOnResponse _ site hσ hout) fun ⟨_, _, _⟩ ⟨_, _, _⟩ hev => ?_
  exact fwd_bind (fwd_encodeEvents lf senv happ _ _ _ _ hev _ _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_encodeOwnKind {v : ServiceV T} (P : List (AnySite T)) (lf : LayoutFacts v) (senv : ServiceEnv L P v lf) (nR : Nat)
    {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)} (happ : Like _ apply apply)
    (data data' : Term (L.sort v.data))
    (now now' fresh fresh' n n' q q' : Term .int) (req req' : Term (.dt senv.dE))
    (xs xs' : PerMachine (fun m => Term (L.sort m.table)) v.machines) (j : Nat) (key : OwnKey)
    (hk : key ∈ L.ownsOf v.event) :
    Fwd (fun _ _ => True) (encodeOwnKind L P v lf senv nR apply data now fresh n q req xs j key hk)
      (encodeOwnKind L P v lf senv nR apply data' now' fresh' n' q' req' xs' j key hk) := by
  unfold encodeOwnKind
  generalize senv.owns key hk = ent
  obtain ⟨sh, -, ⟨code, hcode⟩⟩ := ent
  subst hcode
  cases sh with
  | command x hx Γ site htys =>
    refine fwd_bind_eq fun ⟨_, _⟩ hcc => ?_
    exact fwd_bind (fwd_encodeOwnCommand lf senv x hx (commandCode_like hcc) _ _ site
      (likes_tupleCodes _ _ _ _ _ _ _) happ data data' _ _ _ _ _ _ _ _ _ _ xs xs')
      fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial
  | query x hx Γ site htys =>
    refine fwd_bind_eq fun ⟨_, _⟩ hqc => ?_
    exact fwd_bind (fwd_encodeOwnQuery lf senv x hx (queryCode_like hqc) site
      (likes_tupleCodes _ _ _ _ _ _ _) happ data data' _ _ _ _ _ _ _ _ xs xs')
      fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_encodeOwnStep {v : ServiceV T} (P : List (AnySite T)) (live live' : Option (List SiteId)) (lf : LayoutFacts v)
    (senv : ServiceEnv L P v lf) (K : RequestKeys L v.event)
    {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)} (happ : Like _ apply apply)
    (data data' : Term (L.sort v.data))
    (now now' fresh fresh' n n' q q' : Term .int) (req req' : Term (L.sort (.dsl .request [v.event])))
    (xs xs' : PerMachine (fun m => Term (L.sort m.table)) v.machines) :
    Fwd (fun _ _ => True) (encodeOwnStep L P live v lf senv K apply data now fresh n q req xs)
      (encodeOwnStep L P live' v lf senv K apply data' now' fresh' n' q' req' xs') := by
  unfold encodeOwnStep
  refine fwd_bind (fwd_mapM (R := Eq) (R' := fun _ _ => True) (fun k k' hk => ?_) (forall2_refl (fun _ => rfl) _))
    fun _ _ _ => fwd_ok trivial
  subst hk
  exact fwd_bind (fwd_encodeOwnKind P lf senv _ happ data data' _ _ _ _ _ _ _ _ _ _ xs xs' _ _ _) fun _ _ _ =>
    fwd_ok trivial

theorem fwd_encodeSettle {v : ServiceV T} (P : List (AnySite T)) (live live' : Option (List SiteId)) (lf : LayoutFacts v)
    (senv : ServiceEnv L P v lf)
    {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)} (happ : Like _ apply apply)
    (dflt : Term (L.sort (.dsl .request [v.event]))) (now now' : Term .int) :
    (fuel k : Nat) → (S S' : List (OwnSlot L v.event)) → (t t' : StepTerms L v lf) →
    Fwd (fun _ _ => True)
      (encodeSettle L P live v lf senv apply dflt now fuel k S t)
      (encodeSettle L P live' v lf senv apply dflt now' fuel k S' t')
  | 0, _, _, _, _, _ => fwd_ok trivial
  | f + 1, k, S, S', t, t' => by
    simp only [encodeSettle]
    refine fwd_bind (fwd_encodeOwnStep P live live' lf senv _ happ _ _ _ _ _ _ _ _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    exact fwd_bind (fwd_encodeSettle P live live' lf senv happ dflt now now' f (k + 1) _ _ _ _) fun _ _ _ => fwd_ok trivial

theorem fwd_encodeInstInvariants {d e : Ty} (m : MachineV T d e) (me : MachineEnv L m)
    {inv : RulesCode L (Ty.machineContext d m.key m.state)} (hinv : RulesLike inv) (tbl tbl' : Term (L.sort m.table))
    (data data' : Term (L.sort d)) (now now' : Term .int) :
    Fwd (fun _ _ => True) (encodeInstInvariants L m me inv tbl data now)
      (encodeInstInvariants L m me inv tbl' data' now') := by
  unfold encodeInstInvariants
  refine fwd_bind (fwd_mapM (R := fun _ _ => True) (R' := fun _ _ => True) (fun a b _ => ?_)
    (forall2_true (by simp [instSlotsOf, slotsOf]))) fun _ _ _ => fwd_bind_same fun _ => fwd_ok trivial
  obtain ⟨_, _, _⟩ := a
  obtain ⟨_, _, _⟩ := b
  simp only [instCheckAt, instContextT]
  exact fwd_bind (fwd_ctorOf _ _ _ _) fun _ _ _ => fwd_bind (fwd_rulesApply (by exact trivial) hinv) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
    fwd_ok trivial

theorem fwd_encodeInstChecks {d e : Ty} : (ms : List (MachineV T d e)) → (mes : PerMachine (MachineEnv L) ms) →
    (xs xs' : PerMachine (fun m => Term (L.sort m.table)) ms) → (data data' : Term (L.sort d)) →
    (now now' : Term .int) →
    Fwd (fun _ _ => True) (encodeInstChecks L ms mes xs data now) (encodeInstChecks L ms mes xs' data' now')
  | [], .nil, .nil, .nil, _, _, _, _ => fwd_ok trivial
  | m :: ms, .cons me mes, .cons x xs, .cons x' xs', data, data', now, now' => by
    simp only [encodeInstChecks]
    refine fwd_bind_eq fun ⟨_, _⟩ hinv => ?_
    refine fwd_bind (fwd_encodeInstInvariants m me (ruleCodes_like _ _ _ (show RuleV.codes L m.invariants = _ from me.code.invariants.2 ▸ hinv)) x x' data data' now now')
      fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    exact fwd_bind (fwd_encodeInstChecks ms mes xs xs' data data' now now') fun ⟨_, _⟩ ⟨_, _⟩ _ =>
      fwd_ok trivial

theorem fwd_instFitsT {d e : Ty} (hd : d.termCoded = true) : (ms : List (MachineV T d e)) →
    (mes : PerMachine (MachineEnv L) ms) → (data data' : Term (L.sort d)) →
    Fwd (fun _ _ => True) (instFitsT L hd ms mes data) (instFitsT L hd ms mes data')
  | [], .nil, _, _ => fwd_ok trivial
  | m :: ms, .cons me mes, data, data' => by
    simp only [instFitsT]
    exact fwd_bind_eq fun ⟨_, _⟩ hic => fwd_bind
      (closure_self _ (show m.instances.code L = _ from me.code.instances.2 ▸ hic) _ _ ⟨like_ofSorted, trivial⟩)
      fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_bind (fwd_instFitsT hd ms mes data data') fun _ _ _ => fwd_ok trivial

theorem fwd_encodeFinish {v : ServiceV T} (P : List (AnySite T)) (live live' : Option (List SiteId)) (lf : LayoutFacts v)
    (senv : ServiceEnv L P v lf)
    {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)} (happ : Like _ apply apply)
    {inv : RulesCode L v.data} (hinv : RulesLike inv) (now now' fresh fresh' : Term .int)
    (pending pending' : Term (L.sort (pendingTable T))) (o o' : EventsOut L v lf) :
    Fwd (fun _ _ => True) (encodeFinish L P live v lf senv apply inv now fresh pending o)
      (encodeFinish L P live' v lf senv apply inv now' fresh' pending' o') := by
  unfold encodeFinish
  refine fwd_bind (fwd_encodeSettle P live live' lf senv happ _ now now' _ _ _ _ ⟨.bool false, o, fresh⟩
    ⟨.bool false, o', fresh'⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  refine fwd_bind (R := fun _ _ => True) (by unfold encodePending; exact fwd_bind_same fun _ => fwd_ok trivial)
    fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  refine fwd_bind (R := fun _ _ => True) (by unfold encodeInvariants; exact fwd_rulesApply like_ofSorted hinv)
    fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  refine fwd_bind (fwd_encodeInstChecks _ _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  exact fwd_bind (fwd_instFitsT _ _ _ _ _) fun _ _ _ => fwd_ok trivial

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

theorem commandEnv_like {x : CommandV T v.data v.event v.caller} {ce : CommandEnv L v x} {c : Term .bool}
    (h : CommandEnv.of L v x = .ok (ce, c)) : CommandLike ce.code := by
  obtain ⟨cc, ks⟩ := ce
  exact commandCode_like (CommandEnv.of_ok h).1

theorem queryEnv_like {d c : Ty} {q : QueryV T d c} {qe : QueryEnv L q} {k : Term .bool}
    (h : QueryEnv.of L q = .ok (qe, k)) : RulesLike qe.code.validates ∧ Like _ qe.code.resolve qe.code.resolve := by
  simp only [QueryEnv.of] at h
  obtain ⟨⟨qc, cq⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨ks, -, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  exact queryCode_like h1

theorem fwd_encodeAdmit {i c : Ty} (hi : i.termCoded = true) (hc : c.termCoded = true) {validates : RulesCode L i}
    (ha : RulesLike validates) (callers : List (Term (L.sort c))) (caller caller' : Term (L.sort c))
    (payload payload' : Term (L.sort i)) :
    Fwd (fun _ _ => True) (encodeAdmit L T hi hc validates callers caller payload)
      (encodeAdmit L T hi hc validates callers caller' payload') := by
  unfold encodeAdmit
  exact fwd_bind (fwd_mapM (R := Eq) (R' := fun _ _ => True) (fun _ _ hk => hk ▸ fwd_eqCode)
    (forall2_refl (fun _ => rfl) _)) fun _ _ _ =>
    fwd_bind (fwd_rulesApply like_ofSorted ha) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

/-- `finish'` has terms wherever `finish` has, whatever the terms the two are given. -/
def FinishLike {v : ServiceV T} {lf : LayoutFacts v} (finish finish' : FinishFn L v lf) : Prop :=
  ∀ now now' fresh fresh' pending pending' o o',
    Fwd (fun _ _ => True) (finish now fresh pending o) (finish' now' fresh' pending' o')

theorem finishLike_encodeFinish {v : ServiceV T} (P : List (AnySite T)) (live live' : Option (List SiteId)) (lf : LayoutFacts v)
    (senv : ServiceEnv L P v lf) {fin : ServiceCode L v} (hfin : Like _ fin.apply fin.apply ∧ RulesLike fin.invariants) :
    FinishLike (encodeFinish L P live v lf senv fin.apply fin.invariants)
      (encodeFinish L P live' v lf senv fin.apply fin.invariants) :=
  fun _ _ _ _ _ _ _ _ => fwd_encodeFinish P live live' lf senv hfin.1 hfin.2 _ _ _ _ _ _ _ _

theorem fwd_encodeCommandWith {v : ServiceV T} (P : List (AnySite T)) (lf : LayoutFacts v)
    (senv : ServiceEnv L P v lf) {events events' : EventsFn L v lf} (hevs : EventsLike events events')
    {finish finish' : FinishFn L v lf} (hf : FinishLike finish finish')
    (x : CommandV T v.data v.event v.caller) (hx : x ∈ v.commands)
    {ce : CommandEnv L v x} (hcc : CommandLike ce.code) {S S' : SymState L v}
    (caller caller' : Term (L.sort v.caller)) (payload payload' : Term (L.sort x.payload)) :
    Fwd (fun _ _ => True) (encodeCommandWith L P v lf senv events finish x hx ce S caller payload)
      (encodeCommandWith L P v lf senv events' finish' x hx ce S' caller' payload') := by
  unfold encodeCommandWith
  refine fwd_bind (fwd_encodeAdmit _ _ hcc.validates _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  refine fwd_bind (fwd_encodeDecideWith lf senv hevs x hcc _ _ trivial _ _ _ _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  exact fwd_bind (hf _ _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_encodeQuery {c : Ty} (hct : c.termCoded = true) (q : QueryV T v.data c)
    (C : Found L (Ty.queryContext v.data c q.payload)) (hq : q.payload.termCoded = true ∧ q.result.termCoded = true)
    {qe : QueryEnv L q} (hqe : RulesLike qe.code.validates ∧ Like _ qe.code.resolve qe.code.resolve)
    (S S' : SymState L v) (caller caller' : Term (L.sort c))
    (payload payload' : Term (L.sort q.payload)) :
    Fwd (fun _ _ => True) (encodeQuery L hct q C hq qe S caller payload)
      (encodeQuery L hct q C hq qe S' caller' payload') := by
  unfold encodeQuery
  exact fwd_bind (fwd_encodeAdmit _ _ hqe.1 _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
    fwd_bind (hqe.2 _ _ ⟨trivial, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_ensuresTerm {e : Ty} (sh : PendingShape T e) (hi : sh.payload.termCoded = true)
    (E : Found L (.tuple sh.ensuresΓ)) (de k : Nat) (entry entry' : Term (.dt de))
    {vc vc' : Code L (responseTy sh.result sh.rejection)} (hvc : Like _ vc vc') :
    Fwd (fun _ _ => True) (ensuresTerm L sh hi E de k entry vc) (ensuresTerm L sh hi E de k entry' vc') := by
  unfold ensuresTerm
  split
  · exact fwd_ok trivial
  · exact fwd_bind (Site.code_like _ (likes_tupleCodes _ _ _ _ _ _ _)) fun ⟨_, _⟩ ⟨_, _⟩ ho =>
      fwd_bind (ho _ _ ⟨like_ofSorted, hvc, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_encodeResponseWith {v : ServiceV T} (P : List (AnySite T)) (lf : LayoutFacts v) (k : Nat)
    (sh : PendingShape T v.event) (hm : sh ∈ lf.shapes) (hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true)
    (senv : ServiceEnv L P v lf) {events events' : EventsFn L v lf} (hevs : EventsLike events events')
    {finish finish' : FinishFn L v lf} (hf : FinishLike finish finish')
    (j : Fin senv.nT) {S S' : SymState L v}
    (to to' : Term .int) (value value' : Term (L.sort (responseTy sh.result sh.rejection))) :
    Fwd (fun _ _ => True) (encodeResponseWith L P lf k sh hm hsh senv events finish j S to value)
      (encodeResponseWith L P lf k sh hm hsh senv events' finish' j S' to' value') := by
  unfold encodeResponseWith
  refine fwd_bind (fwd_encodeOnResponse _ _ (likes_tupleCodes _ _ _ _ _ _ _) like_ofSorted)
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ hev => ?_
  refine fwd_bind (fwd_ensuresTerm _ _ _ _ _ _ _ like_ofSorted) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  refine fwd_bind (hevs _ _ _ _ hev _ _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  exact fwd_bind (hf _ _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_encodeEventWith {v : ServiceV T} (P : List (AnySite T)) (lf : LayoutFacts v)
    (senv : ServiceEnv L P v lf) {events events' : EventsFn L v lf} (hevs : EventsLike events events')
    {finish finish' : FinishFn L v lf} (hf : FinishLike finish finish')
    {i : Fin v.subscriptions.length}
    {w : Code L (Ty.fn [(v.subscriptions.get i).event] v.event)} (hw : Like _ w w) {S S' : SymState L v}
    (value value' : Term (L.sort (v.subscriptions.get i).event)) :
    Fwd (fun _ _ => True) (encodeEventWith L P v lf senv events finish w S value)
      (encodeEventWith L P v lf senv events' finish' w S' value') := by
  unfold encodeEventWith encodeWrap
  refine fwd_bind (R := fun _ _ => True)
    (fwd_bind (hw _ _ ⟨like_ofSorted, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial) fun ⟨e, _⟩ ⟨e', _⟩ _ => ?_
  refine fwd_bind (hevs _ _ [(.bool true, e, ())] [(.bool true, e', ())] rfl _ _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  exact fwd_bind (hf _ _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

end

section
variable {L : Layout} {P : List (AnySite T)} {d e : Ty}

def SameLens {β : MachineV T d e → Type} : {ms : List (MachineV T d e)} → PerMachine (fun m => List (β m)) ms →
    PerMachine (fun m => List (β m)) ms → Prop
  | [], .nil, .nil => True
  | _ :: _, .cons a as, .cons b bs => a.length = b.length ∧ SameLens as bs

theorem fwd_encodeTimers (m : MachineV T d e) (me : MachineEnv L m) {tc : Code L _} (htc : Like _ tc tc)
    (tbl tbl' : Term (L.sort m.table)) (data data' : Term (L.sort d)) :
    Fwd (fun a b => a.1.length = b.1.length) (encodeTimers L m me tc tbl data) (encodeTimers L m me tc tbl' data') := by
  unfold encodeTimers
  refine fwd_bind (fwd_mapM (R := fun _ _ => True) (R' := fun _ _ => True) (fun a b _ => ?_)
    (forall2_true (by simp [instSlotsOf, slotsOf]))) fun _ _ h => fwd_ok (by simpa using forall2_length h)
  obtain ⟨_, _, _⟩ := a
  obtain ⟨_, _, _⟩ := b
  simp only [timerSlot, timerContextT]
  exact fwd_bind (fwd_ctorOf _ _ _ _) fun _ _ _ => fwd_bind (htc _ _ ⟨trivial, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
    fwd_ok trivial

theorem fwd_timersAll : (ms : List (MachineV T d e)) → (mes : PerMachine (MachineEnv L) ms) →
    (xs xs' : PerMachine (fun m => Term (L.sort m.table)) ms) → (data data' : Term (L.sort d)) →
    Fwd (fun a b => SameLens a.1 b.1) (timersAll L ms mes xs data) (timersAll L ms mes xs' data')
  | [], .nil, .nil, .nil, _, _ => fwd_ok trivial
  | m :: ms, .cons me mes, .cons x xs, .cons x' xs', data, data' => by
    simp only [timersAll]
    refine fwd_bind_eq fun ⟨_, _⟩ htc => ?_
    rw [me.code.timer.2] at htc
    exact fwd_bind (fwd_encodeTimers m me (timerCode_like htc) x x' data data') fun ⟨_, _⟩ ⟨_, _⟩ h1 =>
      fwd_bind (fwd_timersAll ms mes xs xs' data data') fun ⟨_, _⟩ ⟨_, _⟩ h2 => fwd_ok ⟨h1, h2⟩

theorem fwd_encodeFire (m : MachineV T d e) (me : MachineEnv L m) {fx : Code L _} (hfx : Like _ fx fx)
    {St St' : List (InstanceSlot L m × Term (L.sort (Ty.option (Ty.timer m.state))))} (hSt : St.length = St'.length)
    (kc? kc?' : Option (Code L m.key)) (hkc : kc?.isSome = kc?'.isSome) (data data' : Term (L.sort d))
    (now now' : Term .int) :
    Fwd (fun _ _ => True) (encodeFire L m me fx St kc? data now) (encodeFire L m me fx St' kc?' data' now') := by
  unfold encodeFire
  refine fwd_bind_same fun ⟨_, _⟩ => fwd_bind (fwd_mapM (R := fun _ _ => True) (R' := fun _ _ => True)
    (fun a b _ => ?_) (forall2_true hSt)) fun _ _ _ => fwd_ok trivial
  obtain ⟨⟨_, _, _⟩, _⟩ := a
  obtain ⟨⟨_, _, _⟩, _⟩ := b
  simp only [fireAt, instContextT]
  refine fwd_bind (R := fun _ _ => True) ?_ fun _ _ _ => fwd_bind (fwd_ctorOf _ _ _ _) fun _ _ _ =>
    fwd_bind (hfx _ _ ⟨trivial, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial
  unfold firesT
  cases kc? <;> cases kc?' <;> simp only [Option.isSome_none, Option.isSome_some, reduceCtorEq] at hkc
  · exact fwd_ok trivial
  · exact fwd_bind fwd_eqCode fun _ _ _ => fwd_ok trivial

theorem splitTerm_same {m : MachineV T d e} {ms : List (MachineV T d e)}
    {tm tm' : Option ((j : Fin (m :: ms).length) × Term (L.sort ((m :: ms).get j).key))}
    (h : tm.map (·.1) = tm'.map (·.1)) :
    (splitTerm tm).1.isSome = (splitTerm tm').1.isSome ∧ (splitTerm tm).2.map (·.1) = (splitTerm tm').2.map (·.1) := by
  rcases tm with _ | ⟨⟨_ | j, hj⟩, k⟩ <;> rcases tm' with _ | ⟨⟨_ | j', hj'⟩, k'⟩ <;>
    simp_all [splitTerm]

theorem fwd_encodeFires : (ms : List (MachineV T d e)) → (mes : PerMachine (MachineEnv L) ms) →
    (tmss tmss' : PerMachine (fun m => List (InstanceSlot L m × Term (L.sort (Ty.option (Ty.timer m.state))))) ms) →
    SameLens tmss tmss' → (tm tm' : Option ((j : Fin ms.length) × Term (L.sort (ms.get j).key))) →
    tm.map (·.1) = tm'.map (·.1) → (data data' : Term (L.sort d)) → (now now' : Term .int) →
    Fwd (fun _ _ => True) (encodeFires L ms mes tmss tm data now) (encodeFires L ms mes tmss' tm' data' now')
  | [], .nil, .nil, .nil, _, _, _, _, _, _, _, _ => fwd_ok trivial
  | m :: ms, .cons me mes, .cons St tmss, .cons St' tmss', ⟨hl, hs⟩, tm, tm', htm, data, data', now, now' => by
    simp only [encodeFires]
    have hsp := splitTerm_same htm
    refine fwd_bind_eq fun ⟨_, _⟩ hfx => ?_
    rw [me.code.entry.2] at hfx
    exact fwd_bind (fwd_encodeFire m me (closure_self _ hfx) hl _ _ (by simpa using hsp.1) data data' now now')
      fun ⟨_, _⟩ ⟨_, _⟩ _ =>
      fwd_bind (fwd_encodeFires ms mes tmss tmss' hs _ _ hsp.2 data data' now now') fun ⟨_, _⟩ ⟨_, _⟩ _ =>
        fwd_ok trivial

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

theorem fwd_encodeClockWith {v : ServiceV T} (P : List (AnySite T)) (lf : LayoutFacts v)
    (senv : ServiceEnv L P v lf) {finish finish' : FinishFn L v lf} (hf : FinishLike finish finish')
    {S S' : SymState L v}
    (time time' : Term .int)
    (tm tm' : Option ((j : Fin v.machines.length) × Term (L.sort (v.machines.get j).key)))
    (htm : tm.map (·.1) = tm'.map (·.1)) :
    Fwd (fun _ _ => True) (encodeClockWith L P v lf senv finish S time tm)
      (encodeClockWith L P v lf senv finish' S' time' tm') := by
  unfold encodeClockWith
  refine fwd_bind (fwd_timersAll _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ hl => ?_
  refine fwd_bind (fwd_encodeFires _ _ _ _ hl _ _ htm _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  exact fwd_bind (hf _ _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

/-- The two inputs are of one input kind, at the same pending slot, and differ at most in their terms. -/
def SymInput.Same {lf : LayoutFacts v} {n : Nat} : SymInput L v lf n → SymInput L v lf n → Prop
  | .command i .., .command i' .. => i = i'
  | .query i .., .query i' .. => i = i'
  | .event i _, .event i' _ => i = i'
  | .response k j .., .response k' j' .. => k = k' ∧ j = j'
  | .unmatched t .., .unmatched t' .. => t = t'
  | .clock _, .clock _ => True
  | .timer j _, .timer j' _ => j = j'
  | _, _ => False

theorem SymInput.same_refl {lf : LayoutFacts v} {n : Nat} (inp : SymInput L v lf n) : inp.Same inp := by
  cases inp <;> simp [SymInput.Same]

/-- `parts'` has terms wherever `parts` has, with the service's code. -/
def PartsLike {lf : LayoutFacts v} (parts parts' : StepParts L v lf) : Prop :=
  ∀ fin, ServiceCode.of L v = .ok fin →
    EventsLike (parts.events fin) (parts'.events fin) ∧ ∀ live live', FinishLike (parts.finish live fin) (parts'.finish live' fin)

theorem encodeStepWith_like {lf : LayoutFacts v} (P : List (AnySite T)) (senv : ServiceEnv L P v lf) {parts parts' : StepParts L v lf}
    (hpl : PartsLike parts parts')
    {S S' : SymState L v} {inp inp' : SymInput L v lf senv.nT} (hs : inp.Same inp') :
    Fwd (fun _ _ => True) (encodeStepWith L P v senv parts S inp) (encodeStepWith L P v senv parts' S' inp') := by
  unfold encodeStepWith
  refine fwd_bind_eq fun fin hfin => ?_
  rw [senv.code.service.2] at hfin
  have hf := serviceCode_like hfin
  obtain ⟨hevs, hfl⟩ := hpl fin hfin
  cases inp <;> cases inp' <;> simp only [SymInput.Same] at hs
  case command.command i caller payload i' caller' payload' =>
    obtain rfl : i = i' := hs
    refine fwd_bind_eq fun ⟨_, _⟩ hce => ?_
    rw [(senv.code.commands.get _).2] at hce
    exact fwd_bind (fwd_encodeCommandWith P _ senv hevs (hfl _ _) _ _ (commandEnv_like hce) _ _ _ _)
      fun ⟨_, _⟩ ⟨_, _⟩ _ =>
      fwd_bind_same fun _ => fwd_ok trivial
  case query.query i caller payload i' caller' payload' =>
    obtain rfl : i = i' := hs
    refine fwd_bind_eq fun ⟨_, _⟩ hqe => ?_
    rw [(senv.code.queries.get _).2] at hqe
    exact fwd_bind (fwd_encodeQuery _ _ _ _ (queryEnv_like hqe) S S' _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
      fwd_ok trivial
  case response.response k j to value k' j' to' value' =>
    obtain ⟨rfl, rfl⟩ := hs
    exact fwd_bind (fwd_encodeResponseWith P _ _ _ _ _ senv hevs (hfl _ _) j _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
      fwd_bind_same fun _ => fwd_ok trivial
  case unmatched.unmatched => subst hs; exact fwd_ok trivial
  case event.event i value i' value' =>
    obtain rfl : i = i' := hs
    refine fwd_bind_eq fun ⟨_, _⟩ hw => ?_
    rw [(senv.code.wraps.get _).2] at hw
    exact fwd_bind (fwd_encodeEventWith P _ senv hevs (hfl _ _) (closure_self _ hw) _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
      fwd_bind_same fun _ => fwd_ok trivial
  case clock.clock =>
    exact fwd_bind (fwd_encodeClockWith P _ senv (hfl _ _) _ _ none none rfl) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
      fwd_bind_same fun _ => fwd_ok trivial
  case timer.timer j key j' key' =>
    subst hs
    exact fwd_bind (fwd_encodeClockWith P _ senv (hfl _ _) _ _ (some ⟨j, key⟩) (some ⟨j, key'⟩) rfl)
      fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_bind_same fun _ => fwd_ok trivial

theorem encodeStep_like {lf : LayoutFacts v} (P : List (AnySite T)) (senv : ServiceEnv L P v lf) {S S' : SymState L v}
    {inp inp' : SymInput L v lf senv.nT} (hs : inp.Same inp') :
    Fwd (fun _ _ => True) (encodeStep L P v senv S inp) (encodeStep L P v senv S' inp') := by
  unfold encodeStep
  refine encodeStepWith_like (parts := stepParts L P v senv) (parts' := stepParts L P v senv) P senv
    (fun fin hfin => ⟨eventsLike_encodeEvents _ senv (serviceCode_like hfin).1, fun live live' => ?_⟩) hs
  exact finishLike_encodeFinish P live live' lf senv (serviceCode_like hfin)

end

end Tazuna.Smt
