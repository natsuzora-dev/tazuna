import Tazuna.Smt.Step
import Tazuna.Smt.Like

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {L : Layout} {P : List (AnySite T)}

theorem encodeOnResponse_length {e t : Ty} {Γ : List Ty} (EL : FoundColl L T (.list e) [e]) (d : SiteDef T L Γ [t] (.list e))
    (σ σ' : Codes L Γ) (ans ans' : Code L t) :
    (encodeOnResponse L EL d σ ans).1.length = (encodeOnResponse L EL d σ' ans').1.length :=
  slotsOf_length _ _ _ _ _ _

end

section
variable {L : Layout} {P : List (AnySite T)} {d e : Ty}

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
    (nl dt dU : Nat) (cx cx' : Code L (Ty.reactionContext d)) {evc evc' : Code L v.event} {heT : v.event.termCoded = true} :
    (xs : List (ReactionV T d v.event)) → (rcs : PerItem (ReactionDef L heT) xs) →
    (n n' q q' : Term .int) →
    Fwd (fun _ _ => True) (reactionSlots L lf os senv nl dt dU cx evc xs rcs n q)
      (reactionSlots L lf os senv nl dt dU cx' evc' xs rcs n' q')
  | [], .nil, _, _, _, _ => fwd_ok trivial
  | x :: xs, .cons rc rcs, n, n', q, q' => by
    simp only [reactionSlots]
    exact fwd_bind (fwd_reactionSlots lf os senv nl dt dU cx cx' xs rcs _ _ _ _)
      fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ _ => fwd_ok trivial

theorem fwd_encodeReactions {v : ServiceV T} (lf : LayoutFacts v) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L v.event ds) (senv : StepEnv L lf)
    (he : v.event.termCoded = true) (xs : List (ReactionV T d v.event))
    (rcs : PerItem (ReactionDef L he) xs) (data data' : Term (L.sort d)) (now now' : Term .int)
    (ev ev' : Term (L.sort v.event)) (n n' q q' : Term .int) :
    Fwd (fun _ _ => True) (encodeReactions L lf os senv he xs rcs data now ev n q)
      (encodeReactions L lf os senv he xs rcs data' now' ev' n' q') := by
  cases xs with
  | nil => cases rcs; exact fwd_ok trivial
  | cons x xs =>
    simp only [encodeReactions, reactionContextT]
    exact fwd_bind (fwd_ctorOf _ _ _ _) fun _ _ _ => fwd_bind_same fun ⟨_, _, _⟩ => fwd_bind_same fun ⟨_, _⟩ =>
      fwd_reactionSlots lf os senv _ _ _ _ _ (x :: xs) rcs _ _ _ _

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

theorem fwd_encodeEvents {v : ServiceV T} (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    {apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data}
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
    refine fwd_bind (fwd_encodeStarts _ _ _ _ _ _ _ _ _ _ _) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ _ => ?_
    refine fwd_bind (fwd_encodeReactions _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ _ => ?_
    exact fwd_bind (fwd_encodeEvents lf senv now now' S S' (by simpa using h) _ _ _ _ _ _ _ _) fun _ _ _ =>
      fwd_ok trivial

/-- `events'` has terms wherever `events` has, for any terms and any slots as many as the other's. -/
def EventsLike {v : ServiceV T} {lf : LayoutFacts v} (events events' : EventsFn L v lf) : Prop :=
  ∀ now now' (S S' : List (Slot [L.sort v.event])), S.length = S'.length → ∀ data data' xs xs' n n' q q',
    Fwd (fun _ _ => True) (events now S data xs n q) (events' now' S' data' xs' n' q')

theorem eventsLike_encodeEvents {v : ServiceV T} (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    {apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data} :
    EventsLike (encodeEvents L v lf senv apply) (encodeEvents L v lf senv apply) :=
  fun now now' S S' h => fwd_encodeEvents lf senv now now' S S' h

theorem fwd_encodeDecideWith {v : ServiceV T} (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    {events events' : EventsFn L v lf} (hevs : EventsLike events events') {side : Side}
    (x : CommandEntry T v.data v.event side) (cc : CommandCode L x)
    (D : Found L (Ty.result (.list v.event) x.rejection)) (A : Found L (side.after v.data x.payload))
    {ctx ctx' : Code L (side.commandContext v.data x.payload)} (now now' : Term .int)
    (data data' : Term (L.sort v.data))
    (xs xs' : PerMachine (fun m => Term (L.sort m.table)) v.machines) (n n' q q' : Term .int) :
    Fwd (fun _ _ => True)
      (encodeDecideWith L v lf senv events x cc D A ctx now data xs n q)
      (encodeDecideWith L v lf senv events' x cc D A ctx' now' data' xs' n' q') := by
  unfold encodeDecideWith
  refine fwd_bind (hevs now now' _ _ (by simp [gateSlots, slotsOf]) data data' xs xs' n n' q q')
    fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  exact fwd_ok trivial

theorem fwd_encodeOwnCommand {v : ServiceV T} (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    (x : OwnCommandV T v.data v.event) (hx : x ∈ v.ownCommands) (cc : CommandCode L x)
    (N : Found L Ty.nil) (R : Found L (Ty.result Ty.nil x.rejection)) {Γ : List Ty}
    (d : SiteDef T L Γ [Ty.result Ty.nil x.rejection] (.list v.event)) (σ σ' : Codes L Γ)
    {apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data}
    (data data' : Term (L.sort v.data))
    (now now' fresh fresh' n n' q q' : Term .int)
    (payload payload' : Term (L.sort x.payload))
    (xs xs' : PerMachine (fun m => Term (L.sort m.table)) v.machines) :
    Fwd (fun _ _ => True)
      (encodeOwnCommand L v lf senv x hx cc N R d σ apply data now fresh n q payload xs)
      (encodeOwnCommand L v lf senv x hx cc N R d σ' apply data' now' fresh' n' q' payload' xs') := by
  unfold encodeOwnCommand
  refine fwd_bind (fwd_encodeDecideWith lf senv (eventsLike_encodeEvents lf senv) x cc _ _ now now'
    data data' xs xs' n n' q q')
    fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  dsimp only
  exact fwd_bind (fwd_encodeEvents lf senv _ _ _ _ (encodeOnResponse_length _ d σ σ' _ _) _ _ _ _ _ _ _ _)
    fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_encodeOwnQuery {v : ServiceV T} (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    (x : OwnQueryV T v.data) (hx : x ∈ v.ownQueries) {qc : QueryCode L x}
    {Γ : List Ty}
    (d : SiteDef T L Γ [x.result] (.list v.event)) (σ σ' : Codes L Γ)
    {apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data}
    (data data' : Term (L.sort v.data))
    (now now' n n' q q' : Term .int)
    (payload payload' : Term (L.sort x.payload))
    (xs xs' : PerMachine (fun m => Term (L.sort m.table)) v.machines) :
    Fwd (fun _ _ => True)
      (encodeOwnQuery L v lf senv x hx qc d σ apply data now n q payload xs)
      (encodeOwnQuery L v lf senv x hx qc d σ' apply data' now' n' q' payload' xs') := by
  unfold encodeOwnQuery
  dsimp only
  exact fwd_bind (fwd_encodeEvents lf senv _ _ _ _ (encodeOnResponse_length _ d σ σ' _ _) _ _ _ _ _ _ _ _)
    fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_encodeOwnKind {v : ServiceV T} (P : List (AnySite T)) (lf : LayoutFacts v) (senv : ServiceEnv L P v lf) (nR : Nat)
    {apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data}
    (data data' : Term (L.sort v.data))
    (now now' fresh fresh' n n' q q' : Term .int) (req req' : Term (.dt senv.dE))
    (xs xs' : PerMachine (fun m => Term (L.sort m.table)) v.machines) (j : Nat) (key : OwnKey)
    (hk : key ∈ L.ownsOf v.event) :
    Fwd (fun _ _ => True) (encodeOwnKind L P v lf senv nR apply data now fresh n q req xs j key hk)
      (encodeOwnKind L P v lf senv nR apply data' now' fresh' n' q' req' xs' j key hk) := by
  unfold encodeOwnKind
  generalize senv.owns key hk = ent
  obtain ⟨sh, -, ⟨⟨_, _⟩, -⟩, ⟨d, -⟩⟩ := ent
  cases sh with
  | command x hx Γ site htys =>
    exact fwd_bind (fwd_encodeOwnCommand lf senv x hx _ _ _ d _ _ data data' _ _ _ _ _ _ _ _ _ _ xs xs')
      fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial
  | query x hx Γ site htys =>
    exact fwd_bind (fwd_encodeOwnQuery lf senv x hx d _ _ data data' _ _ _ _ _ _ _ _ xs xs')
      fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_encodeOwnStep {v : ServiceV T} (P : List (AnySite T)) (live live' : Option (List SiteId)) (lf : LayoutFacts v)
    (senv : ServiceEnv L P v lf) (K : RequestKeys L v.event)
    {apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data}
    (data data' : Term (L.sort v.data))
    (now now' fresh fresh' n n' q q' : Term .int) (req req' : Term (L.sort (.dsl .request [v.event])))
    (xs xs' : PerMachine (fun m => Term (L.sort m.table)) v.machines) :
    Fwd (fun _ _ => True) (encodeOwnStep L P live v lf senv K apply data now fresh n q req xs)
      (encodeOwnStep L P live' v lf senv K apply data' now' fresh' n' q' req' xs') := by
  unfold encodeOwnStep
  refine fwd_bind (fwd_mapM (R := Eq) (R' := fun _ _ => True) (fun k k' hk => ?_) (forall2_refl (fun _ => rfl) _))
    fun _ _ _ => fwd_ok trivial
  subst hk
  exact fwd_bind (fwd_encodeOwnKind P lf senv _ data data' _ _ _ _ _ _ _ _ _ _ xs xs' _ _ _) fun _ _ _ =>
    fwd_ok trivial

theorem fwd_encodeSettle {v : ServiceV T} (P : List (AnySite T)) (live live' : Option (List SiteId)) (lf : LayoutFacts v)
    (senv : ServiceEnv L P v lf)
    {apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data}
    (dflt : Term (L.sort (.dsl .request [v.event]))) (now now' : Term .int) :
    (fuel k : Nat) → (S S' : List (OwnSlot L v.event)) → (t t' : StepTerms L v lf) →
    Fwd (fun _ _ => True)
      (encodeSettle L P live v lf senv apply dflt now fuel k S t)
      (encodeSettle L P live' v lf senv apply dflt now' fuel k S' t')
  | 0, _, _, _, _, _ => fwd_ok trivial
  | f + 1, k, S, S', t, t' => by
    simp only [encodeSettle]
    refine fwd_bind (fwd_encodeOwnStep P live live' lf senv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    exact fwd_bind (fwd_encodeSettle P live live' lf senv dflt now now' f (k + 1) _ _ _ _) fun _ _ _ => fwd_ok trivial

theorem fwd_encodeFinish {v : ServiceV T} (P : List (AnySite T)) (live live' : Option (List SiteId)) (lf : LayoutFacts v)
    (senv : ServiceEnv L P v lf)
    {apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data}
    {inv : RulesCode L v.data} (now now' fresh fresh' : Term .int)
    (pending pending' : Term (L.sort (pendingTable T))) (o o' : EventsOut L v lf) :
    Fwd (fun _ _ => True) (encodeFinish L P live v lf senv apply inv now fresh pending o)
      (encodeFinish L P live' v lf senv apply inv now' fresh' pending' o') := by
  unfold encodeFinish
  refine fwd_bind (fwd_encodeSettle P live live' lf senv _ now now' _ _ _ _ ⟨.bool false, o, fresh⟩
    ⟨.bool false, o', fresh'⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  refine fwd_bind (R := fun _ _ => True) (by unfold encodePending; exact fwd_bind_same fun _ => fwd_ok trivial)
    fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  split; split
  exact fwd_ok trivial

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

theorem fwd_encodeAdmit {i c : Ty} (hi : i.termCoded = true) (hc : c.termCoded = true) {validates : RulesCode L i}
    (callers : List (Term (L.sort c))) (caller caller' : Term (L.sort c))
    (payload payload' : Term (L.sort i)) :
    Fwd (fun _ _ => True) (encodeAdmit L T hi hc validates callers caller payload)
      (encodeAdmit L T hi hc validates callers caller' payload') := by
  unfold encodeAdmit
  exact fwd_bind (fwd_mapM (R := Eq) (R' := fun _ _ => True) (fun _ _ hk => hk ▸ fwd_eqCode)
    (forall2_refl (fun _ => rfl) _)) fun _ _ _ =>
    fwd_ok trivial

/-- `finish'` has terms wherever `finish` has, whatever the terms the two are given. -/
def FinishLike {v : ServiceV T} {lf : LayoutFacts v} (finish finish' : FinishFn L v lf) : Prop :=
  ∀ now now' fresh fresh' pending pending' o o',
    Fwd (fun _ _ => True) (finish now fresh pending o) (finish' now' fresh' pending' o')

theorem finishLike_encodeFinish {v : ServiceV T} (P : List (AnySite T)) (live live' : Option (List SiteId)) (lf : LayoutFacts v)
    (senv : ServiceEnv L P v lf) {fin : ServiceCode L v} :
    FinishLike (encodeFinish L P live v lf senv fin.apply fin.invariants)
      (encodeFinish L P live' v lf senv fin.apply fin.invariants) :=
  fun _ _ _ _ _ _ _ _ => fwd_encodeFinish P live live' lf senv _ _ _ _ _ _ _ _

theorem fwd_encodeCommandWith {v : ServiceV T} (P : List (AnySite T)) (lf : LayoutFacts v)
    (senv : ServiceEnv L P v lf) {events events' : EventsFn L v lf} (hevs : EventsLike events events')
    {finish finish' : FinishFn L v lf} (hf : FinishLike finish finish')
    (x : CommandV T v.data v.event v.caller) (hx : x ∈ v.commands)
    (ce : CommandEnv L v x) {S S' : SymState L v}
    (caller caller' : Term (L.sort v.caller)) (payload payload' : Term (L.sort x.payload)) :
    Fwd (fun _ _ => True) (encodeCommandWith L P v lf senv events finish x hx ce S caller payload)
      (encodeCommandWith L P v lf senv events' finish' x hx ce S' caller' payload') := by
  unfold encodeCommandWith
  refine fwd_bind (fwd_encodeAdmit _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  refine fwd_bind (fwd_encodeDecideWith lf senv hevs x _ _ _ _ _ _ _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  exact fwd_bind (hf _ _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_encodeQuery {c : Ty} (hct : c.termCoded = true) (q : QueryV T v.data c)
    (C : Found L (Ty.queryContext v.data c q.payload)) (hq : q.payload.termCoded = true ∧ q.result.termCoded = true)
    (qe : QueryEnv L q)
    (S S' : SymState L v) (caller caller' : Term (L.sort c))
    (payload payload' : Term (L.sort q.payload)) :
    Fwd (fun _ _ => True) (encodeQuery L hct q C hq qe S caller payload)
      (encodeQuery L hct q C hq qe S' caller' payload') := by
  unfold encodeQuery
  exact fwd_bind (fwd_encodeAdmit _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_encodeResponseWith {v : ServiceV T} (P : List (AnySite T)) (lf : LayoutFacts v) (k : Nat)
    (sh : PendingShape T v.event) (hm : sh ∈ lf.shapes) (hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true)
    (rd : ResponseDefs L sh) (senv : ServiceEnv L P v lf) {events events' : EventsFn L v lf} (hevs : EventsLike events events')
    {finish finish' : FinishFn L v lf} (hf : FinishLike finish finish')
    (j : Fin senv.nT) {S S' : SymState L v}
    (to to' : Term .int) (value value' : Term (L.sort (responseTy sh.result sh.rejection))) :
    Fwd (fun _ _ => True) (encodeResponseWith L P lf k sh hm hsh rd senv events finish j S to value)
      (encodeResponseWith L P lf k sh hm hsh rd senv events' finish' j S' to' value') := by
  unfold encodeResponseWith
  dsimp only
  refine fwd_bind (hevs _ _ _ _ (encodeOnResponse_length _ _ _ _ _ _) _ _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  exact fwd_bind (hf _ _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_encodeEventWith {v : ServiceV T} (P : List (AnySite T)) (lf : LayoutFacts v)
    (senv : ServiceEnv L P v lf) {events events' : EventsFn L v lf} (hevs : EventsLike events events')
    {finish finish' : FinishFn L v lf} (hf : FinishLike finish finish')
    {i : Fin v.subscriptions.length}
    (w : HandlerDef L [(v.subscriptions.get i).event] v.event) {S S' : SymState L v}
    (value value' : Term (L.sort (v.subscriptions.get i).event)) :
    Fwd (fun _ _ => True) (encodeEventWith L P v lf senv events finish w S value)
      (encodeEventWith L P v lf senv events' finish' w S' value') := by
  unfold encodeEventWith encodeWrap
  refine fwd_bind (R := fun _ _ => True) (fwd_ok trivial) fun ⟨e, _⟩ ⟨e', _⟩ _ => ?_
  refine fwd_bind (hevs _ _ [(.bool true, e, ())] [(.bool true, e', ())] rfl _ _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  exact fwd_bind (hf _ _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

end

section
variable {L : Layout} {P : List (AnySite T)} {d e : Ty}

def SameLens {β : MachineV T d e → Type} : {ms : List (MachineV T d e)} → PerMachine (fun m => List (β m)) ms →
    PerMachine (fun m => List (β m)) ms → Prop
  | [], .nil, .nil => True
  | _ :: _, .cons a as, .cons b bs => a.length = b.length ∧ SameLens as bs

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

theorem fwd_encodeClockWith {v : ServiceV T} (P : List (AnySite T)) (lf : LayoutFacts v)
    (senv : ServiceEnv L P v lf) {finish finish' : FinishFn L v lf} (hf : FinishLike finish finish')
    {S S' : SymState L v}
    (time time' : Term .int)
    (tm tm' : Option ((j : Fin v.machines.length) × Term (L.sort (v.machines.get j).key))) :
    Fwd (fun _ _ => True) (encodeClockWith L P v lf senv finish S time tm)
      (encodeClockWith L P v lf senv finish' S' time' tm') := by
  unfold encodeClockWith
  split; split; split; split
  exact fwd_bind (hf _ _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

/-- The two inputs are of one input kind, at the same pending slot, and differ at most in their terms. -/
def SymInput.Same {lf : LayoutFacts v} {n : Nat} : SymInput L v lf n → SymInput L v lf n → Prop
  | .command i .., .command i' .. => i = i'
  | .query i .., .query i' .. => i = i'
  | .event i _, .event i' _ => i = i'
  | .response k j .., .response k' j' .. => k = k' ∧ j = j'
  | .clock _, .clock _ => True
  | .timer j _, .timer j' _ => j = j'
  | _, _ => False

theorem SymInput.same_refl {lf : LayoutFacts v} {n : Nat} (inp : SymInput L v lf n) : inp.Same inp := by
  cases inp <;> simp [SymInput.Same]

/-- `parts'` has terms wherever `parts` has, with the service's code. -/
def PartsLike {lf : LayoutFacts v} (parts parts' : StepParts L v lf) : Prop :=
  ∀ hd he fin, ServiceCode.of L v hd he = .ok fin →
    EventsLike (parts.events fin) (parts'.events fin) ∧ ∀ live live', FinishLike (parts.finish live fin) (parts'.finish live' fin)

theorem encodeStepWith_like {lf : LayoutFacts v} (P : List (AnySite T)) (senv : ServiceEnv L P v lf) {parts parts' : StepParts L v lf}
    (hpl : PartsLike parts parts')
    {S S' : SymState L v} {inp inp' : SymInput L v lf senv.nT} (hs : inp.Same inp') :
    Fwd (fun _ _ => True) (encodeStepWith L P v senv parts S inp) (encodeStepWith L P v senv parts' S' inp') := by
  unfold encodeStepWith
  obtain ⟨hevs, hfl⟩ := hpl _ _ _ senv.code.service.2
  cases inp <;> cases inp' <;> simp only [SymInput.Same] at hs
  case command.command i caller payload i' caller' payload' =>
    obtain rfl : i = i' := hs
    exact fwd_bind (fwd_encodeCommandWith P _ senv hevs (hfl _ _) _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial
  case query.query i caller payload i' caller' payload' =>
    obtain rfl : i = i' := hs
    exact fwd_bind (fwd_encodeQuery _ _ _ _ _ S S' _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
      fwd_ok trivial
  case response.response k j to value k' j' to' value' =>
    obtain ⟨rfl, rfl⟩ := hs
    exact fwd_bind (fwd_encodeResponseWith P _ _ _ _ _ _ senv hevs (hfl _ _) j _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
      fwd_ok trivial
  case event.event i value i' value' =>
    obtain rfl : i = i' := hs
    exact fwd_bind (fwd_encodeEventWith P _ senv hevs (hfl _ _) _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial
  case clock.clock =>
    exact fwd_bind (fwd_encodeClockWith P _ senv (hfl _ _) _ _ none none) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial
  case timer.timer j key j' key' =>
    subst hs
    exact fwd_bind (fwd_encodeClockWith P _ senv (hfl _ _) _ _ (some ⟨j, key⟩) (some ⟨j, key'⟩))
      fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem encodeStep_like {lf : LayoutFacts v} (P : List (AnySite T)) (senv : ServiceEnv L P v lf) {S S' : SymState L v}
    {inp inp' : SymInput L v lf senv.nT} (hs : inp.Same inp') :
    Fwd (fun _ _ => True) (encodeStep L P v senv S inp) (encodeStep L P v senv S' inp') := by
  unfold encodeStep
  refine encodeStepWith_like (parts := stepParts L P v senv) (parts' := stepParts L P v senv) P senv
    (fun _ _ _ _ => ⟨eventsLike_encodeEvents _ senv, fun live live' => finishLike_encodeFinish P live live' lf senv⟩) hs

end

end Tazuna.Smt
