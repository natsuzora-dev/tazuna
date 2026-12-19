import Tazuna.Smt.PendingEntry
import Tazuna.Smt.Handlers
import Tazuna.Smt.LayoutHas

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

/-- What one step's encoding reads of the layout for the service `v`: the request and pending entry datatypes, the
pending table, and their defaults. The pending entry type is read under the service's layout table `lf.table`. -/
structure StepEnv (L : Layout) {v : ServiceV T} (lf : LayoutFacts v) where
  dE : Nat
  nE : Nat
  hE : L.find? (.dsl .request [v.event]) = some (dE, nE)
  dP : Nat
  nP : Nat
  hPE : L.find? (pendingEntry T) = some (dP, nP)
  dT : Nat
  nT : Nat
  dtT : Nat
  hT : collD L lf.table (pendingTable T) [.dsl .fresh [], pendingEntry T] = .ok (dT, nT, dtT)
  dflt : Tm (L.sort (.dsl .request [v.event]))
  pdflt : Tm (L.sort (pendingEntry T))
  optMs : Found L (Ty.option (.point .ms))
  requests : RequestKeys L v.event

def StepEnv.of (L : Layout) {v : ServiceV T} (lf : LayoutFacts v) : EncM (StepEnv L lf) :=
  match hE : L.find? (.dsl .request [v.event]), hPE : L.find? (pendingEntry T),
    hT : collD L lf.table (pendingTable T) [.dsl .fresh [], pendingEntry T] with
  | some (dE, nE), some (dP, nP), .ok (dT, nT, dtT) => do
    let dflt ← needO (lacks T (.dsl .request [v.event])) (requestDefault L T v.event)
    let pdflt ← needO (lacks lf.table (pendingEntry T)) (defaultT L lf.table (pendingEntry T))
    pure ⟨dE, nE, hE, dP, nP, hPE, dT, nT, dtT, hT, dflt, pdflt, ← Found.of L T (Ty.option (.point .ms)),
      RequestKeys.of L v.event⟩
  | none, _, _ => gap (lacks T (.dsl .request [v.event]))
  | _, none, _ => gap (lacks lf.table (pendingEntry T))
  | _, _, .error r => throw r

/-- The defaults a step reads are built in every table after. -/
theorem StepEnv.of_made (L : Layout) {v : ServiceV T} (lf : LayoutFacts v) (st : Interning) :
    MadeOk st ((StepEnv.of L lf).run st) fun X s => s.dflt.Valid X ∧ s.pdflt.Valid X := by
  unfold StepEnv.of
  split
  · refine MadeOk.bind (MadeOk.needO (requestDefault_made _ st)) fun _ st1 _ hd => ?_
    refine MadeOk.bind (MadeOk.needO (defaultT_made _ st1)) fun _ st2 h2 hp => ?_
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ _ => True) fun _ _ _ _ => trivial) fun _ st3 h3 _ => ?_
    exact MadeOk.pure fun X hX => ⟨hd X (h2.trans (h3.trans hX)), hp X (h3.trans hX)⟩
  · exact MadeOk.throw
  · exact MadeOk.throw
  · exact MadeOk.throw

/-- Each machine's environment, its handlers defined: every machine's errors, not only the first's. -/
def machineEnvs (L : Layout) {d e : Ty} (hd : d.termCoded = true) (he : e.termCoded = true) :
    (ms : List (MachineV T d e)) → (∀ m ∈ ms, m.key.termCoded = true) →
    B (Except (List EncodeGaps) (PerMachine (MachineEnv L) ms))
  | [], _ => pure (.ok .nil)
  | m :: ms, hk => do
    let r ← bothAll (do
        match ← bothAll (MachineCode.of L hd he m) (MachineChecks.of L m) with
        | .ok (mc, ck) => singleB (MachineEnv.of L hd he m (hk m (by simp)) mc ck)
        | .error e => pure (.error e))
      (machineEnvs L hd he ms fun m' h => hk m' (by simp [h]))
    pure ((fun p => .cons p.1 p.2) <$> r)

/-- Each machine's environment holds what `MachineEnv.Ok` says in every table after. -/
theorem machineEnvs_made (L : Layout) {d e : Ty} (hd : d.termCoded = true) (he : e.termCoded = true) :
    (ms : List (MachineV T d e)) → (hk : ∀ m ∈ ms, m.key.termCoded = true) → (st : Interning) →
    MadeAll st (machineEnvs L hd he ms hk st) fun X mes => ∀ p ∈ mes.toSigma, p.2.Ok X
  | [], _, _ => MadeAll.pure fun a ha _ _ p hp => by cases ha; simp [PerMachine.toSigma] at hp
  | m :: ms, hk, st => by
    simp only [machineEnvs]
    refine MadeAll.map (MadeAll.mono (MadeAll.bothAll (P := fun X (me : MachineEnv L m) => me.Ok X) ?_
      fun st' _ => machineEnvs_made L hd he ms _ st') fun T p _ hp => ?_)
    · refine Made.bind' (MadeAll.bothAll (MachineCode.of_made hd he m st) fun st' _ => MachineChecks.of_made m st')
        fun r st1 _ hr => ?_
      cases r with
      | ok mc =>
        have h := hr _ (TermTable.Le.refl _) _ rfl
        exact MadeAll.singleB (MachineEnv.of_made hd he m _ h.1 h.2 (TermTable.Le.refl _))
      | error _ => exact MadeAll.pure fun a ha => nomatch ha
    · simp only [PerMachine.toSigma_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨hp.1, hp.2⟩

def siteFor (P : List (AnySite T)) (t : Ty) (k : SiteKey) : Option ((Γ : List Ty) × StructureFreeSite T Γ t) :=
  (sitesOf P t).find? fun s => siteMatch s.2 k

theorem siteFor_spec {P : List (AnySite T)} {t : Ty} {k : SiteKey} {Γ : List Ty} {s : StructureFreeSite T Γ t}
    (h : siteFor P t k = some ⟨Γ, s⟩) : s.any ∈ P ∧ s.site = k.site ∧ Γ = k.Γ := by
  have hm := List.mem_of_find?_eq_some h
  have hs := List.find?_some h
  simp only [siteMatch, Bool.and_eq_true, beq_iff_eq] at hs
  exact ⟨mem_sitesOf.1 hm, hs.1, eq_of_sames hs.2⟩

inductive OwnShape (v : ServiceV T) (key : OwnKey) where
  | command (x : OwnCommandV T v.data v.event) (hx : x ∈ v.ownCommands) (Γ : List Ty)
      (site : StructureFreeSite T Γ (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event)))
      (htys : key.stepTys = [Ty.nil, Ty.result Ty.nil x.rejection, .tuple Γ])
  | query (x : OwnQueryV T v.data) (hx : x ∈ v.ownQueries) (Γ : List Ty)
      (site : StructureFreeSite T Γ (Ty.fn [x.result] (.list v.event))) (htys : key.stepTys = [.tuple Γ])

def ownShape (v : ServiceV T) (P : List (AnySite T)) : (key : OwnKey) → Option (OwnShape v key)
  | .command _ name i j a =>
    match Step.ownCommand (v := v) name i j with
    | some ⟨x, hx, _, hj⟩ =>
      match hs : siteFor P (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event)) a with
      | some ⟨Γ, s⟩ => some (.command x hx Γ s (by simp only [OwnKey.stepTys, hj, (siteFor_spec hs).2.2]))
      | none => none
    | none => none
  | .query _ name i o a =>
    match Step.ownQuery (v := v) name i o with
    | some ⟨x, hx, _⟩ =>
      match hs : siteFor P (Ty.fn [x.result] (.list v.event)) a with
      | some ⟨Γ, s⟩ => some (.query x hx Γ s (by simp only [OwnKey.stepTys, (siteFor_spec hs).2.2]))
      | none => none
    | none => none

/-- The codes of an own kind's handlers: its command's or its query's. -/
abbrev OwnShape.Code (L : Layout) {v : ServiceV T} {key : OwnKey} : OwnShape v key → Type
  | .command x .. => CommandCode L x
  | .query x .. => QueryCode L x

def OwnShape.code (L : Layout) {v : ServiceV T} {key : OwnKey} (tys : TermTys v) :
    (sh : OwnShape v key) → EncM (sh.Code L × Tm .bool)
  | .command x hx .. => CommandCode.of L x (tys.ownCommands x hx)
  | .query x hx .. => QueryCode.of L x (tys.ownQueries x hx)

/-- The definition of an own kind's `on_response`: its site's, applied to the command's result or the query's. -/
abbrev OwnShape.Response (L : Layout) {v : ServiceV T} {key : OwnKey} : OwnShape v key → Type
  | .command x _ Γ _ _ => SiteDef T L Γ [Ty.result Ty.nil x.rejection] (.list v.event)
  | .query x _ Γ _ _ => SiteDef T L Γ [x.result] (.list v.event)

def OwnShape.respond (L : Layout) {v : ServiceV T} {key : OwnKey} (tys : TermTys v) :
    (sh : OwnShape v key) → EncM (sh.Response L)
  | .command _ _ _ site _ => site.define L rfl rfl
  | .query x hx _ site _ => site.define L (by simp [(tys.ownQueries x hx).2]) rfl

/-- An own kind the service sends: its shape, its handlers' codes, and its `on_response`'s definition, each encoded
once. -/
structure OwnEntry (L : Layout) (P : List (AnySite T)) (v : ServiceV T) (tys : TermTys v) (key : OwnKey) where
  shape : OwnShape v key
  shape_eq : ownShape v P key = some shape
  code : DefOf (shape.code L tys)
  onResponse : DefOf (shape.respond L tys)

def OwnEntry.of (L : Layout) (P : List (AnySite T)) (v : ServiceV T) (tys : TermTys v) (key : OwnKey) :
    B (Except (List EncodeGaps) (OwnEntry L P v tys key)) :=
  match h : ownShape v P key with
  | some sh => do
    let r ← bothAll (singleB (sh.code L tys)) (singleB (sh.respond L tys))
    pure ((fun (c, r) => ⟨sh, h, c, r⟩) <$> r)
  | none => pure (.error [(EncodeGap.layout (.externalKind key.name.name) : EncodeGaps)])

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}
open TermTable

/-- What an own kind's handler codes built in `X` mean: its command's or query's definitions, and a condition exact
for their fittings. -/
def OwnShape.CodeOk (X : TermTable) {key : OwnKey} : (sh : OwnShape v key) → sh.Code L × Tm .bool → Prop
  | .command x .., c => CommandCode.Ok X c.1 ∧ c.2.Valid X ∧ ∀ M, (X.Holds M c.2 ↔
      RuleV.fits L.count x.validates ∧ (x.decide.fits L.count).1 ∧ RuleV.fits L.count x.ensures)
  | .query x .., c => QueryCode.Ok X c.1 ∧ c.2.Valid X ∧ ∀ M, (X.Holds M c.2 ↔
      RuleV.fits L.count x.validates ∧ (x.resolve.fits L.count).1)

/-- What an own kind's `on_response` built in `X` means: its site's function. -/
def OwnShape.ResponseOk (X : TermTable) {key : OwnKey} : (sh : OwnShape v key) → sh.Response L → Prop
  | .command _ _ _ site _, d => SiteDef.Ok X site d
  | .query _ _ _ site _, d => SiteDef.Ok X site d

theorem OwnShape.CodeOk.le {X X' : TermTable} {key : OwnKey} {sh : OwnShape v key} {c : sh.Code L × Tm .bool}
    (h : sh.CodeOk X c) (hle : X.Le X') : sh.CodeOk X' c := by
  cases sh with
  | command => exact ⟨h.1.le hle, h.2.1.le hle, fun M => (Holds.le hle h.2.1.1).trans (h.2.2 M)⟩
  | query => exact ⟨h.1.le hle, h.2.1.le hle, fun M => (Holds.le hle h.2.1.1).trans (h.2.2 M)⟩

theorem OwnShape.ResponseOk.le {X X' : TermTable} {key : OwnKey} {sh : OwnShape v key} {d : sh.Response L}
    (h : sh.ResponseOk X d) (hle : X.Le X') : sh.ResponseOk X' d := by
  cases sh with
  | command => exact SiteDef.Ok.le h hle
  | query => exact SiteDef.Ok.le h hle

theorem OwnShape.code_made (tys : TermTys v) {key : OwnKey} (sh : OwnShape v key) (st : Interning) :
    MadeOk st ((sh.code L tys).run st) fun X c => sh.CodeOk X c := by
  cases sh with
  | command x hx => exact CommandCode.of_made x (tys.ownCommands x hx) st
  | query x hx => exact QueryCode.of_made x (tys.ownQueries x hx) st

theorem OwnShape.respond_made (tys : TermTys v) {key : OwnKey} (sh : OwnShape v key) (st : Interning) :
    MadeOk st ((sh.respond L tys).run st) fun X d => sh.ResponseOk X d := by
  cases sh with
  | command _ _ _ site => exact site.define_made _ rfl st
  | query _ _ _ site => exact site.define_made _ rfl st

/-- What an own kind's entry built in `X` means: its handlers' codes and its `on_response`. -/
def OwnEntry.Ok (X : TermTable) {tys : TermTys v} {key : OwnKey} (e : OwnEntry L P v tys key) : Prop :=
  e.shape.CodeOk X e.code ∧ e.shape.ResponseOk X e.onResponse

theorem OwnEntry.of_made (tys : TermTys v) (key : OwnKey) (st : Interning) :
    MadeAll st (OwnEntry.of L P v tys key st) fun X e => e.Ok X := by
  generalize hy : OwnEntry.of L P v tys key = y
  unfold OwnEntry.of at hy
  split at hy <;> subst hy
  · rename_i sh _
    exact MadeAll.map (MadeAll.bothAll (MadeAll.singleB (sh.code_made tys st))
      fun st' _ => MadeAll.singleB (sh.respond_made tys st'))
  · exact MadeAll.pure fun _ ha => nomatch ha

end

theorem responseTy_termCoded {o : Ty} (h : o.termCoded = true) : (j : Option Ty) → (responseTy o j).termCoded = true
  | some _ => rfl
  | none => h

/-- A request's `ensures` defined once, if it has one. -/
def _root_.Tazuna.Ir.ExternalShape.ensuresDefine (L : Layout) {e : Ty} (sh : ExternalShape T e)
    (hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true) :
    EncM (Option ((Γ : List Ty) × SiteDef T L Γ [sh.payload, responseTy sh.result sh.rejection] .bool)) :=
  match sh.ensures.get? with
  | none => pure none
  | some ⟨Γ, es⟩ => (fun d => some ⟨Γ, d⟩) <$> es.define L (by simp [hsh.1, responseTy_termCoded hsh.2]) rfl

/-- A pending request's response handlers, each defined once: its `on_response` and its `ensures`. -/
structure ResponseDefs (L : Layout) {e : Ty} (sh : PendingShape T e) where
  hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true
  onResponse : DefOf (sh.onResponse.define L (by simp [responseTy_termCoded hsh.2]) rfl)
  ensures : DefOf (sh.ensuresDefine L hsh)

def ResponseDefs.of (L : Layout) {e : Ty} (sh : PendingShape T e) (hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true) :
    B (Except (List EncodeGaps) (ResponseDefs L sh)) := do
  let r ← bothAll (singleB (sh.onResponse.define L (by simp [responseTy_termCoded hsh.2]) rfl)) (singleB (sh.ensuresDefine L hsh))
  pure ((fun (o, n) => ⟨hsh, o, n⟩) <$> r)

section
variable {L : Layout}
open TermTable

/-- What a request's `ensures` defined in `X` means: none where the request has none, else its site's function. -/
def EnsuresOk (X : TermTable) {e : Ty} (sh : ExternalShape T e)
    (d : Option ((Γ : List Ty) × SiteDef T L Γ [sh.payload, responseTy sh.result sh.rejection] .bool)) : Prop :=
  (sh.ensures.get? = none ∧ d = none) ∨
    ∃ Γ es dΓ, sh.ensures.get? = some ⟨Γ, es⟩ ∧ d = some ⟨Γ, dΓ⟩ ∧ SiteDef.Ok X es dΓ

theorem ensuresDefine_made {e : Ty} (sh : ExternalShape T e)
    (hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true) (st : Interning) :
    MadeOk st ((sh.ensuresDefine L hsh).run st) fun X d => EnsuresOk X sh d := by
  unfold ExternalShape.ensuresDefine
  split
  · rename_i h
    exact MadeOk.pure fun _ _ => .inl ⟨h, rfl⟩
  · rename_i Γ es h
    exact MadeOk.map ((es.define_made _ rfl st).mono fun _ dΓ _ hd => .inr ⟨Γ, es, dΓ, h, rfl, hd⟩)

/-- What a pending request's response handlers defined in `X` mean: each its site's function. -/
def ResponseDefs.Ok (X : TermTable) {e : Ty} {sh : PendingShape T e} (rd : ResponseDefs L sh) : Prop :=
  SiteDef.Ok X sh.onResponse rd.onResponse ∧ EnsuresOk X sh.toExternalShape rd.ensures

theorem ResponseDefs.of_made {e : Ty} (sh : PendingShape T e)
    (hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true) (st : Interning) :
    MadeAll st (ResponseDefs.of L sh hsh st) fun X rd => rd.Ok X :=
  MadeAll.map (MadeAll.bothAll (MadeAll.singleB (sh.onResponse.define_made _ rfl st))
    fun st' _ => MadeAll.singleB (ensuresDefine_made sh.toExternalShape hsh st'))

end

def lacksType (T : TypeTable) (t : Ty) : EncodeGap :=
  if !t.embeddable T then .unencodable (.unsortable t) else .layout (.type t)

/-- A type of a step input's values that the layout `L` codes: `L` holds it under `T`, it has SMT values, and its
tables' keys are keyable, so every atoms check of its values has terms (`atomsOf`). -/
def TyCoded (L : Layout) (T : TypeTable) (t : Ty) : Prop :=
  L.Has T t ∧ t.embeddable T = true ∧ t.keysKeyable T = true

instance {L : Layout} {T : TypeTable} {t : Ty} : Decidable (TyCoded L T t) := by
  unfold TyCoded; infer_instance

/-- The atoms check `W` of the value `x` of a coded type: `atomsT`, which has one for a coded type. -/
def atomsOf {L : Layout} {T : TypeTable} {t : Ty} (h : TyCoded L T t) (W : AtomCheck) (x : B (Tm (L.sort t))) : B (Tm .bool) :=
  fun st => match hr : (atomsT L W T t x).run st with
    | (some c, st') => (c, st')
    | (none, _) => absurd hr fun e => by
      have := atomsT_total (W := W) t h.1 h.2.1 (fun _ => h.2.2) x st
      rw [e] at this; cases this

/-- What a run of `atomsT` claims, its `atomsOf` claims. -/
theorem atomsOf_made {L : Layout} {T : TypeTable} {t : Ty} (h : TyCoded L T t) (W : AtomCheck) (x : B (Tm (L.sort t)))
    {st : Interning} {P : TermTable → Tm .bool → Prop} (hm : MadeO st ((atomsT L W T t x).run st) P) :
    Made st (atomsOf h W x st) P := by
  unfold atomsOf
  split
  · rename_i c st' hr
    rw [hr] at hm
    exact ⟨hm.1, fun X hX => hm.2 X hX c rfl⟩
  · rename_i hr
    have := atomsT_total (W := W) t h.1 h.2.1 (fun _ => h.2.2) x st
    rw [hr] at this; cases this

/-- The sort of a coded type. -/
def TyCoded.sort {L : Layout} {T : TypeTable} {t : Ty} (h : TyCoded L T t) : SmtSort :=
  (L.sort? t).get (sort?_of_has t h.1 (sorted_of_embeddable t h.2.1))

theorem TyCoded.sort_eq {L : Layout} {T : TypeTable} {t : Ty} (h : TyCoded L T t) : L.sort? t = some h.sort :=
  (Option.some_get _).symm

/-- The types of the values a step's input carries, kind by kind, and the service's event, which a deadline's trigger
is. -/
def kindTys (v : ServiceV T) (lf : LayoutFacts v) : List Ty :=
  v.caller :: v.commands.map (·.payload) ++ v.queries.map (·.payload) ++
    lf.shapes.map (fun sh => responseTy sh.result sh.rejection) ++ v.subscriptions.map (·.event) ++
    v.machines.map (·.key) ++ [v.event]

/-- The layout codes every type of `kindTys`, so each input's checks have terms whatever its terms are. -/
def InputsCoded (L : Layout) {v : ServiceV T} (lf : LayoutFacts v) : Prop := ∀ t ∈ kindTys v lf, TyCoded L T t

instance {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} : Decidable (InputsCoded L lf) := by
  unfold InputsCoded; infer_instance

section
variable {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (h : InputsCoded L lf)
include h

theorem InputsCoded.caller : TyCoded L T v.caller := h _ (by simp [kindTys])
theorem InputsCoded.command (i : Fin v.commands.length) : TyCoded L T (v.commands.get i).payload :=
  h _ (List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <|
    List.mem_append_left _ <| List.mem_cons_of_mem _ <| List.mem_map_of_mem (List.get_mem _ _))
theorem InputsCoded.query (i : Fin v.queries.length) : TyCoded L T (v.queries.get i).payload :=
  h _ (List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <|
    List.mem_append_right _ <| List.mem_map_of_mem (List.get_mem _ _))
theorem InputsCoded.response (k : Fin lf.shapes.length) :
    TyCoded L T (responseTy lf.shapes[k].result lf.shapes[k].rejection) :=
  h _ (List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_right _ <|
    List.mem_map_of_mem (f := fun sh : PendingShape T v.event => responseTy sh.result sh.rejection) (List.getElem_mem _))
theorem InputsCoded.event (i : Fin v.subscriptions.length) : TyCoded L T (v.subscriptions.get i).event :=
  h _ (List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_right _ <|
    List.mem_map_of_mem (List.get_mem _ _))
theorem InputsCoded.key (j : Fin v.machines.length) : TyCoded L T (v.machines.get j).key :=
  h _ (List.mem_append_left _ <| List.mem_append_right _ <| List.mem_map_of_mem (List.get_mem _ _))
theorem InputsCoded.trigger : TyCoded L T v.event := h _ (by simp [kindTys])

end

section
variable {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}

inductive SlotRole where
  | int | value
deriving DecidableEq

def SymInput.slots : SymInput L v lf n → List (Ty × SlotRole)
  | .command i .. => [(v.caller, .value), ((v.commands.get i).payload, .value)]
  | .query i .. => [(v.caller, .value), ((v.queries.get i).payload, .value)]
  | .response k .. => [(.int, .int), (responseTy lf.shapes[k].result lf.shapes[k].rejection, .value)]
  | .event i _ => [((v.subscriptions.get i).event, .value)]
  | .clock _ => [(.int, .int)]
  | .timer j _ => [((v.machines.get j).key, .value)]

def SymInput.tys (inp : SymInput L v lf n) : List Ty := inp.slots.map (·.1)

def SymInput.terms : SymInput L v lf n → List Nat
  | .command _ caller payload | .query _ caller payload => [caller, payload]
  | .response _ _ to value => [to, value]
  | .event _ value => [value]
  | .clock advance => [advance]
  | .timer _ k => [k]

end

/-- The sorts of the input's terms, total over coded input types. -/
def SymInput.sorts {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (h : InputsCoded L lf) :
    SymInput L v lf n → List SmtSort
  | .command i .. => [h.caller.sort, (h.command i).sort]
  | .query i .. => [h.caller.sort, (h.query i).sort]
  | .response k .. => [.int, (h.response k).sort]
  | .event i _ => [(h.event i).sort]
  | .clock _ => [.int]
  | .timer j _ => [(h.key j).sort]

/-- Whether the layout codes the input types, or the gap of each type it does not. -/
def InputsCoded.check (L : Layout) {v : ServiceV T} (lf : LayoutFacts v) : Except (List EncodeGaps) (PLift (InputsCoded L lf)) :=
  if h : InputsCoded L lf then .ok ⟨h⟩
  else .error (((kindTys v lf).filter fun t => !decide (TyCoded L T t)).map fun t => (lacksType T t : EncodeGaps))

/-- What the input's values hold where they are well formed (`SymInput.wf`), total over coded input types. -/
def SymInput.wfT {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (h : InputsCoded L lf) :
    SymInput L v lf n → B (Tm .bool)
  | .command i caller payload => do
    B.andT (← atomsOf h.caller .wf (B.var _ caller)) (← atomsOf (h.command i) .wf (B.var _ payload))
  | .query i caller payload => do
    B.andT (← atomsOf h.caller .wf (B.var _ caller)) (← atomsOf (h.query i) .wf (B.var _ payload))
  | .response k _ to value => do B.andT (← B.le (← B.int 0) (← B.var _ to)) (← atomsOf (h.response k) .wf (B.var _ value))
  | .event i value => atomsOf (h.event i) .wf (B.var _ value)
  | .clock advance => do B.le (← B.int 0) (← B.var _ advance)
  | .timer j k => atomsOf (h.key j) .wf (B.var _ k)

section
variable {M : SolverModel}

/-- The well-formedness check of a value read from variable `n`: holds where the value decodes. -/
theorem atomsOf_var_made {L : Layout} {T : TypeTable} {t : Ty} (h : TyCoded L T t) (n : Nat) {st : Interning} :
    Made st (atomsOf h .wf (B.var _ n) st) fun X c => c.Valid X ∧ ∀ M, (∃ y : t.den T, decodeV L t (M.vars n) = some y) →
      X.Holds M c :=
  (atomsOf_made h .wf _ (wfT_made (L := L) (T := T) t fun _ _ => B.var_made _ n)).mono fun _ _ _ hc =>
    ⟨hc.1, fun _ ⟨_, hd⟩ => hc.holds_of_decode hd⟩

theorem natOf_le_made (n : Nat) {st : Interning} :
    Made st ((do B.le (← B.int 0) (← B.var _ n) : B (Tm .bool)) st) fun X c => c.Valid X ∧ ∀ M, (∃ k, natOf (M.vars n) = some k) →
      X.Holds M c :=
  Made.bind' (B.int_made 0) fun z _ _ hz => Made.bind' (B.var_made _ n) fun x st2 h2 hx =>
    (B.le_made ((hz _ h2).1) ((hx _ (TermTable.Le.refl _)).1)).mono fun X c hX hc => ⟨hc.1, fun M ⟨k, hk⟩ => by
      simp [TermTable.Holds, hc.2 M, (hz X (h2.trans (by exact (B.le_made (hz _ h2).1 (hx _ (TermTable.Le.refl _)).1).1.trans hX))).2 M,
        (hx X (by exact (B.le_made (hz _ h2).1 (hx _ (TermTable.Le.refl _)).1).1.trans hX)).2 M, natOf_eq hk, Val.toInt]⟩

/-- The well-formedness check of an input: holds wherever the input decodes. -/
theorem SymInput.wfT_made {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (h : InputsCoded L lf)
    {hc : v.caller.isStructureFree T = true} (inp : SymInput L v lf n) {st : Interning} :
    Made st (inp.wfT h st) fun X c => c.Valid X ∧ ∀ M x, inp.decode M L hc = some x → X.Holds M c := by
  have hand : ∀ {st : Interning} {a b : Tm .bool} {Pa Pb : SolverModel → Prop}, (∀ X, st.tab.Le X → a.Valid X ∧
      ∀ M, Pa M → X.Holds M a) → (∀ X, st.tab.Le X → b.Valid X ∧ ∀ M, Pb M → X.Holds M b) →
      Made st (B.andT a b st) fun X c => c.Valid X ∧ ∀ M, Pa M → Pb M → X.Holds M c :=
    fun ha hb => by
      have hm := B.andT_holds (ha _ (TermTable.Le.refl _)).1 (hb _ (TermTable.Le.refl _)).1
      exact hm.mono fun X _ hX hc => ⟨hc.1, fun M pa pb =>
        (hc.2 M).2 ⟨(ha X (hm.1.trans hX)).2 M pa, (hb X (hm.1.trans hX)).2 M pb⟩⟩
  have pair : ∀ {st : Interning} {x y : B (Tm .bool)} {Pa Pb : SolverModel → Prop},
      (∀ st, Made st (x st) fun X c => c.Valid X ∧ ∀ M, Pa M → X.Holds M c) →
      (∀ st, Made st (y st) fun X c => c.Valid X ∧ ∀ M, Pb M → X.Holds M c) →
      Made st ((do B.andT (← x) (← y) : B (Tm .bool)) st) fun X c => c.Valid X ∧ ∀ M, Pa M → Pb M → X.Holds M c :=
    fun hx hy => Made.bind' (hx _) fun _ _ _ ha => Made.bind' (hy _) fun _ _ h2 hb =>
      hand (fun X hX => ha X (h2.trans hX)) hb
  cases inp with
  | command i caller payload | query i caller payload =>
    simp only [SymInput.wfT]
    refine (pair (fun _ => atomsOf_var_made h.caller caller) (fun _ => atomsOf_var_made _ payload)).mono
      fun X c _ h => ⟨h.1, fun M x hd => ?_⟩
    obtain ⟨y1, h1, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨y2, hy2, -⟩ := Option.map_eq_some_iff.1 hd
    exact h.2 M ⟨y1, h1⟩ ⟨y2, hy2⟩
  | response k j to value =>
    simp only [SymInput.wfT]
    refine (pair (fun _ => natOf_le_made to) (fun _ => atomsOf_var_made (h.response k) value)).mono
      fun X c _ h => ⟨h.1, fun M x hd => ?_⟩
    simp only [SymInput.decode, decodeResponse] at hd
    split at hd
    · obtain ⟨k', h1, hd⟩ := Option.bind_eq_some_iff.1 hd
      obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 hd
      exact h.2 M ⟨k', h1⟩ ⟨y, hy⟩
    · cases hd
  | event i value =>
    refine (atomsOf_var_made (h.event i) value).mono fun X c _ hcX => ⟨hcX.1, fun M x hd => ?_⟩
    obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 hd
    exact hcX.2 M ⟨y, hy⟩
  | clock advance =>
    refine (natOf_le_made advance).mono fun X c _ hcX => ⟨hcX.1, fun M x hd => ?_⟩
    obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.1 hd
    exact hcX.2 M ⟨k, hk⟩
  | timer j k =>
    refine (atomsOf_var_made (h.key j) k).mono fun X c _ hcX => ⟨hcX.1, fun M x hd => ?_⟩
    obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 hd
    exact hcX.2 M ⟨y, hy⟩


/-- The well-formedness check of a value read from variable `n`: where it holds of a value in its sort, the value
decodes. -/
theorem atomsOf_var_total {L : Layout} {T : TypeTable} {t : Ty} (h : TyCoded L T t) (n : Nat) {st : Interning} :
    Made st (atomsOf h .wf (B.var _ n) st) fun X c => ∀ M, Sorted L T t (M.vars n) → X.Holds M c →
      ∃ y : t.den T, decodeV L t (M.vars n) = some y :=
  (atomsOf_made h .wf _ (wfT_made (L := L) (T := T) t fun _ _ => B.var_made _ n)).mono fun _ _ _ hc M hs hH =>
    Option.isSome_iff_exists.1 ((hc.2 M hs).1 hH)

theorem natOf_le_total (n : Nat) {st : Interning} :
    Made st ((do B.le (← B.int 0) (← B.var _ n) : B (Tm .bool)) st) fun X c => ∀ M, (∃ i, M.vars n = .int i) →
      X.Holds M c → ∃ k, natOf (M.vars n) = some k :=
  Made.bind' (B.int_made 0) fun z _ _ hz => Made.bind' (B.var_made _ n) fun x st2 h2 hx =>
    (B.le_made ((hz _ h2).1) ((hx _ (TermTable.Le.refl _)).1)).mono fun X c hX hc M ⟨i, hi⟩ hH => by
      have hle := (B.le_made (hz _ h2).1 (hx _ (TermTable.Le.refl _)).1).1
      simp [TermTable.Holds, hc.2 M, (hz X (h2.trans (hle.trans hX))).2 M, (hx X (hle.trans hX)).2 M, hi,
        Val.toInt] at hH
      exact ⟨i.toNat, by simp [natOf, hi, hH]⟩

/-- The well-formedness check of an input: where it holds of values in their sorts, the input decodes. -/
theorem SymInput.wfT_total {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (h : InputsCoded L lf)
    {hc : v.caller.isStructureFree T = true} (inp : SymInput L v lf n) {st : Interning} :
    Made st (inp.wfT h st) fun X c => ∀ M, Forall2 (fun t x => Sorted L T t (M.vars x)) inp.tys inp.terms →
      X.Holds M c → ∃ x, inp.decode M L hc = some x := by
  have pair : ∀ {st : Interning} {x y : B (Tm .bool)} {Pa Pb : SolverModel → Prop},
      (∀ st, Made st (x st) fun X c => c.Valid X ∧ ∀ M, X.Holds M c → Pa M) →
      (∀ st, Made st (y st) fun X c => c.Valid X ∧ ∀ M, X.Holds M c → Pb M) →
      Made st ((do B.andT (← x) (← y) : B (Tm .bool)) st) fun X c => ∀ M, X.Holds M c → Pa M ∧ Pb M :=
    fun hx hy => Made.bind' (hx _) fun _ _ _ ha => Made.bind' (hy _) fun _ _ h2 hb => by
      have hm := B.andT_holds ((ha _ h2).1) (hb _ (TermTable.Le.refl _)).1
      exact hm.mono fun X _ hX hc M hH => by
        obtain ⟨h1, h2'⟩ := (hc.2 M).1 hH
        exact ⟨(ha X (h2.trans (hm.1.trans hX))).2 M h1, (hb X (hm.1.trans hX)).2 M h2'⟩
  have atoms : ∀ {t : Ty} (ht : TyCoded L T t) (k : Nat) (st : Interning),
      Made st (atomsOf ht .wf (B.var _ k) st) fun X c => c.Valid X ∧ ∀ M, X.Holds M c →
        Sorted L T t (M.vars k) → ∃ y : t.den T, decodeV L t (M.vars k) = some y :=
    fun ht k _ => (Made.and (atomsOf_var_made ht k) (atomsOf_var_total ht k)).mono
      fun _ _ _ h => ⟨h.1.1, fun M hH hs => h.2 M hs hH⟩
  have nat : ∀ (k : Nat) (st : Interning),
      Made st ((do B.le (← B.int 0) (← B.var _ k) : B (Tm .bool)) st) fun X c => c.Valid X ∧ ∀ M, X.Holds M c →
        (∃ i, M.vars k = .int i) → ∃ m, natOf (M.vars k) = some m :=
    fun k _ => (Made.and (natOf_le_made k) (natOf_le_total k)).mono fun _ _ _ h => ⟨h.1.1, fun M hH hs => h.2 M hs hH⟩
  cases inp with
  | command i caller payload =>
    refine (pair (fun st => atoms h.caller caller st) (fun st => atoms (h.command i) payload st)).mono
      fun X c _ hX M hs hH => ?_
    obtain ⟨y1, h1⟩ := (hX M hH).1 hs.1
    obtain ⟨y2, h2⟩ := (hX M hH).2 hs.2.1
    exact ⟨_, by simp only [SymInput.decode, h1, h2]; rfl⟩
  | query i caller payload =>
    refine (pair (fun st => atoms h.caller caller st) (fun st => atoms (h.query i) payload st)).mono
      fun X c _ hX M hs hH => ?_
    obtain ⟨y1, h1⟩ := (hX M hH).1 hs.1
    obtain ⟨y2, h2⟩ := (hX M hH).2 hs.2.1
    exact ⟨_, by simp only [SymInput.decode, h1, h2]; rfl⟩
  | response k j to value =>
    refine (pair (fun st => nat to st) (fun st => atoms (h.response k) value st)).mono fun X c _ hX M hs hH => ?_
    obtain ⟨m, hm⟩ := (hX M hH).1 (by simpa [Sorted] using hs.1)
    obtain ⟨y, hy⟩ := (hX M hH).2 hs.2.1
    have hrs : (responseTy lf.shapes[k].result lf.shapes[k].rejection).isStructureFree T = true :=
      lf.shapes[k].response_isStructureFree
    exact Option.isSome_iff_exists.1 (by simp only [SymInput.decode, decodeResponse, hrs, dite_true, hm,
      Option.bind_some, hy, Option.map_some, Option.isSome_some])
  | event i value =>
    refine (atoms (h.event i) value st).mono fun X c _ hX M hs hH => ?_
    obtain ⟨y, hy⟩ := hX.2 M hH hs.1
    exact ⟨_, by simp only [SymInput.decode, hy]; rfl⟩
  | clock advance =>
    refine (nat advance st).mono fun X c _ hX M hs hH => ?_
    obtain ⟨m, hm⟩ := hX.2 M hH (by simpa [Sorted] using hs.1)
    exact ⟨_, by simp only [SymInput.decode, hm]; rfl⟩
  | timer j key =>
    refine (atoms (h.key j) key st).mono fun X c _ hX M hs hH => ?_
    obtain ⟨y, hy⟩ := hX.2 M hH hs.1
    exact ⟨_, by simp only [SymInput.decode, hy]; rfl⟩
end

section
variable (L : Layout) {P : List (AnySite T)}

/-- The collection of type `c` holding the items, in its slots, with the default items in the free ones; none when
they do not fit. -/
def collT (T : TypeTable) (c : Ty) (item : List Ty) (xs : List (SlotItems (item.map L.sort)))
    (hs : L.sort c = .dt (L.dtOf c) := by rfl) : OptionT B (Tm (L.sort c)) := do
  let (_, n, dt) ← OptionT.mk (pure (L.coll? c item))
  let dflt ← OptionT.mk (do pure (← (defaultItems L T item).run).toOption)
  if xs.length ≤ n then
    let tr ← B.lit true
    let ff ← B.lit false
    pure ((← slotsTerm (L.dtOf c) dt (xs.map (tr, ·) ++ List.replicate (n - xs.length) (ff, dflt))).cast hs.symm)
  else failure

def initState {v : ServiceV T} (lf : LayoutFacts v) : OptionT B (SymState L v) := do
  let r ← ((← OptionT.mk (pure (embedT (T := T) L v.data (Ty.up _ v.data_isStructureFree v.initial)))) : B _)
  let p ← collT L lf.table (pendingTable T) [.dsl .fresh [], pendingEntry T] []
  let tables ← tablesOf v.machines
  let z ← B.int 0
  pure ⟨r, z, z, z, p, tables⟩
where
  tablesOf : (ms : List (MachineV T v.data v.event)) → OptionT B (PerMachine (fun m => Tm (L.sort m.table)) ms)
    | [] => pure .nil
    | m :: ms => do
      let t ← collT L T m.table [m.key, m.state] []
      pure (.cons t (← tablesOf ms))

end

section
variable {L : Layout}

private theorem slotsDen_items {ss : List SmtSort} {X : TermTable} {M : SolverModel} {tr : Tm .bool}
    (htr : X.den M tr.id = .bool true) {R : List (Slot ss)} {rv : List (Bool × List Val)} (hR : SlotsDen X M R rv) :
    (xs : List (SlotItems ss)) →
    SlotsDen X M (xs.map (tr, ·) ++ R) (xs.map (fun x => (true, x.dens X M)) ++ rv)
  | [] => hR
  | _ :: xs => ⟨htr, rfl, slotsDen_items htr hR xs⟩

private theorem slotsDen_free {ss : List SmtSort} {X : TermTable} {M : SolverModel} {ff : Tm .bool}
    (hff : X.den M ff.id = .bool false) (d : SlotItems ss) :
    (k : Nat) → SlotsDen X M (List.replicate k (ff, d)) (List.replicate k (false, d.dens X M))
  | 0 => trivial
  | k + 1 => ⟨hff, rfl, slotsDen_free hff d k⟩

/-- A collection's term holds its items' and its defaults' nodes; its value is the collection whose occupied slots
are the items'. -/
theorem collT_made (T : TypeTable) (c : Ty) (item : List Ty) (xs : List (SlotItems (item.map L.sort)))
    (hs : L.sort c = .dt (L.dtOf c)) {st : Interning} (hx : ∀ x ∈ xs, x.Valid st.tab) :
    MadeO st ((collT L T c item xs hs).run st) fun X r => r.Valid X ∧ ∀ M, ∃ d n dt sv,
      L.coll? c item = some (d, n, dt) ∧ sv.length = n ∧ X.den M r.id = slotsVal d dt sv ∧
      (∀ p ∈ sv, p.2.length = item.length) ∧ occupied sv = xs.map (·.dens X M) := by
  unfold collT
  refine MadeO.mk_bind fun ⟨d, n, dt⟩ hco => ?_
  refine MadeO.bind (P := fun X (d : SlotItems _) => d.Valid X) ?_ fun dflt st1 h1 hd => ?_
  · refine Made.bind' (defaultItems_made (L := L) (T := T) item st) fun r st1 _ hr => Made.pure' fun X hX a ha => ?_
    cases r with
    | ok b => exact Option.some.inj ha ▸ hr X hX b rfl
    | error _ => cases ha
  · split
    · rename_i hle
      refine MadeO.bind (MadeO.ofB (B.lit_made true)) fun tr st2 h2 htr => ?_
      refine MadeO.bind (MadeO.ofB (B.lit_made false)) fun ff st3 h3 hff => ?_
      refine MadeO.bind (MadeO.ofB (slotsTerm_made fun sl hsl => ?_)) fun r st4 h4 hr =>
        MadeO.pure fun X hX => ⟨(hr X hX).1.cast _, fun M => ?_⟩
      · simp only [List.mem_append, List.mem_map, List.mem_replicate] at hsl
        rcases hsl with ⟨x, hxs, rfl⟩ | ⟨-, rfl⟩
        · exact ⟨(htr _ h3).1, (hx x hxs).le (h1.trans (h2.trans h3))⟩
        · exact ⟨(hff _ (TermTable.Le.refl _)).1, hd _ (h2.trans h3)⟩
      · have l4 := h4.trans hX
        refine ⟨d, n, dt, xs.map (fun x => (true, x.dens X M)) ++
          List.replicate (n - xs.length) (false, dflt.dens X M), hco, by simp; omega, ?_, ?_, ?_⟩
        · rw [Tm.cast_id, ← Layout.dtOf_eq (Layout.coll?_eq.1 hco).1, (hr X hX).2 M _ (slotsDen_items ((htr X (h3.trans l4)).2 M)
            (slotsDen_free ((hff X l4).2 M) dflt _) xs)]
        · intro p hp
          simp only [List.mem_append, List.mem_map, List.mem_replicate] at hp
          rcases hp with ⟨x, -, rfl⟩ | ⟨-, rfl⟩ <;> simp [SlotItems.length_dens]
        · simp [occupied, List.filterMap_append, List.filterMap_map, Function.comp_def]
    · exact MadeO.failure

/-- An empty table's term relates to the empty table. -/
theorem collT_nil_rel {k w : Ty} {x : (Ty.table k w).den T} (hx : x.1 = []) {X : TermTable} {M : SolverModel} {r : Tm (L.sort (.table k w))}
    (h : ∃ d n dt sv, L.coll? (.table k w) [k, w] = some (d, n, dt) ∧ sv.length = n ∧ X.den M r.id = slotsVal d dt sv ∧
      (∀ p ∈ sv, p.2.length = [k, w].length) ∧ occupied sv = ([] : List (SlotItems ([k, w].map L.sort))).map (·.dens X M)) :
    RelV (T := T) L (.table k w) x (X.den M r.id) := by
  obtain ⟨d, n, dt, sv, hco, hl, hv, hw, hocc⟩ := h
  refine (RelWith_table L).2 ⟨d, n, dt, sv, hco, hl, hv, hw, x.1, .refl _, ?_⟩
  unfold Holds2
  rw [hocc, hx]
  trivial

theorem Ty.up_table_length (k w : Ty) (h : (Ty.table k w).isStructureFree T = true) (x : (Ty.table k w).den0 T) :
    (Ty.up (T := T) (.table k w) h x).1.length = x.1.length := by
  have hk : k.isStructureFree T = true := (Bool.and_eq_true _ _ ▸ h).1
  have hw : w.isStructureFree T = true := (Bool.and_eq_true _ _ ▸ h).2
  rw [Ty.up_table k w h hk hw, List.length_map]

theorem initState_tablesOf_made {v : ServiceV T} (lf : LayoutFacts v) :
    (ms : List (MachineV T v.data v.event)) → (st : Interning) →
    MadeO st ((initState.tablesOf L ms).run st) fun X ts => (∀ p ∈ ts.toSigma, p.2.Valid X) ∧
      ∀ M, MachinesRel X M L ms ts (PerMachine.ofFn (fun _ => ⟨[], .nil⟩) ms)
  | [], _ => MadeO.pure fun _ _ => ⟨fun _ h => (nomatch h), fun _ => trivial⟩
  | m :: ms, st => by
    simp only [initState.tablesOf]
    refine MadeO.bind (collT_made T m.table [m.key, m.state] [] rfl fun _ h => nomatch h) fun t st1 _ ht => ?_
    refine MadeO.bind (initState_tablesOf_made lf ms st1) fun ts st2 h2 hts => MadeO.pure fun X hX => ⟨?_, fun M => ?_⟩
    · intro x hx
      simp only [PerMachine.toSigma, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact (ht X (h2.trans hX)).1
      · exact (hts X hX).1 x hx
    · have hnil : (Ty.up (T := T) m.table m.table_isStructureFree ⟨[], List.Pairwise.nil⟩).1 = [] := by
        have := Ty.up_table_length (T := T) m.key m.state m.table_isStructureFree ⟨[], List.Pairwise.nil⟩
        exact List.eq_nil_of_length_eq_zero this
      exact ⟨⟨⟨[], List.Pairwise.nil⟩, collT_nil_rel hnil ((ht X (h2.trans hX)).2 M), by
        simp [instancesIn, instancesOf]⟩, (hts X hX).2 M⟩

/-- The initial state's terms are built in every table after, and mean the initial state there. -/
theorem initState_made {v : ServiceV T} (lf : LayoutFacts v) (st : Interning) :
    MadeO st ((initState L lf).run st) fun X S => S.Valid X ∧ ∀ M, StateRel X M L lf S (Step.State.init v) := by
  unfold initState
  refine MadeO.mk_bind fun y hy => ?_
  obtain ⟨w, hw, hm⟩ := embedT_made (st := st) hy
  refine MadeO.bind (MadeO.ofB hm) fun r st1 _ hr => ?_
  refine MadeO.bind (collT_made lf.table (pendingTable T) _ [] rfl fun _ h => nomatch h) fun p st2 h2 hp => ?_
  refine MadeO.bind (initState_tablesOf_made lf v.machines st2) fun ts st3 h3 hts => ?_
  refine MadeO.bind (MadeO.ofB (B.int_made 0)) fun z st4 h4 hz => MadeO.pure fun X hX => ?_
  have hz' := hz X hX
  have hrX := hr X (h2.trans (h3.trans (h4.trans hX)))
  refine ⟨⟨hrX.1, hz'.1, hz'.1, hz'.1, (hp X (h3.trans (h4.trans hX))).1, (hts X (h4.trans hX)).1⟩, fun M =>
    ⟨by rw [hrX.2 M]; exact embed_rel _ _ w hw, by rw [hz'.2 M]; rfl, by rw [hz'.2 M]; rfl, by rw [hz'.2 M]; rfl,
      ⟨⟨[], List.Pairwise.nil⟩, collT_nil_rel rfl ((hp X (h3.trans (h4.trans hX))).2 M), .nil⟩,
      (hts X (h4.trans hX)).2 M⟩⟩

theorem MachinesRel.le {v : ServiceV T} {X X' : TermTable} {M : SolverModel} (hle : X.Le X') :
    (ms : List (MachineV T v.data v.event)) → (xs : PerMachine (fun m => Tm (L.sort m.table)) ms) →
    (sms : Step.Machines ms) → (∀ p ∈ xs.toSigma, p.2.Valid X) → MachinesRel X M L ms xs sms → MachinesRel X' M L ms xs sms
  | [], .nil, .nil, _, _ => trivial
  | _ :: ms, .cons x xs, .cons _ sms, hv, h => by
    obtain ⟨⟨tbl, hr, he⟩, h⟩ := h
    have hx : x.Valid X := hv ⟨_, x⟩ (by simp [PerMachine.toSigma])
    exact ⟨⟨tbl, by rw [TermTable.den_le hle M hx.1]; exact hr, he⟩,
      MachinesRel.le hle ms xs sms (fun p hp => hv p (by simp [PerMachine.toSigma, hp])) h⟩

theorem StateRel.le {v : ServiceV T} {lf : LayoutFacts v} {X X' : TermTable} {M : SolverModel} {S : SymState L v}
    {s : State v} (hle : X.Le X') (hv : S.Valid X) (h : StateRel X M L lf S s) : StateRel X' M L lf S s where
  data := by rw [TermTable.den_le hle M hv.1.1]; exact h.data
  now := by rw [TermTable.den_le hle M hv.2.1.1]; exact h.now
  fresh := by rw [TermTable.den_le hle M hv.2.2.1.1]; exact h.fresh
  nextId := by rw [TermTable.den_le hle M hv.2.2.2.1.1]; exact h.nextId
  pending := by rw [TermTable.den_le hle M hv.2.2.2.2.1.1]; exact h.pending
  machines := MachinesRel.le hle _ _ _ hv.2.2.2.2.2 h.machines

end

/-- The gap of an initial state with no terms: its data's slots exceed the bounds, or the layout lacks its type. -/
def initGap (L : Layout) (v : ServiceV T) : EncodeGap :=
  if (embedV (T := T) L v.data (Ty.up _ v.data_isStructureFree v.initial)).isSome then .layout (.type v.data)
  else .unencodable (.slots v.data)

/-- What a service's reactions read of the layout: their context's datatype, the request list each returns, and the
empty tuple a request slot's tail is. -/
structure ReactionsEnv (L : Layout) (T : TypeTable) (d e : Ty) where
  context : Found L (Ty.reactionContext d)
  requests : FoundColl L T (.list (.dsl .request [e])) [.dsl .request [e]]
  unit : Found L (.tuple [])

/-- The reactions' layout parts, checked only for a service with reactions, the only one that reads them. -/
def ReactionsEnv.of (L : Layout) (T : TypeTable) (d e : Ty) {α : Type} :
    (xs : List α) → Except (List EncodeGaps) (xs ≠ [] → ReactionsEnv L T d e)
  | [] => .ok fun h => absurd rfl h
  | _ :: _ => (fun ((c, r), u) _ => ⟨c, r, u⟩) <$> both (both (single (Found.of L T (Ty.reactionContext d)))
      (single (FoundColl.of L T (.list (.dsl .request [e])) [.dsl .request [e]]))) (single (Found.of L T (.tuple [])))

/-- The caller type's equality, defined when a command or query admits callers: admission compares the caller with
each one its handler lists. -/
def callerEqOf (L : Layout) (T : TypeTable) (v : ServiceV T) :
    B (Except (List EncodeGaps) (v.commands ≠ [] ∨ v.queries ≠ [] → DefOf (eqFn L T v.caller))) :=
  if h : v.commands.isEmpty ∧ v.queries.isEmpty then pure (.ok fun h' => absurd h' (by simp_all [List.isEmpty_iff]))
  else do pure ((fun e _ => e) <$> (← singleB (eqFn L T v.caller)))

/-- What a service's questions read, each built once: its layout's parts, its handlers' definitions, its input types'
coding and its initial state. -/
structure ServiceParts (L : Layout) (P : List (AnySite T)) (v : ServiceV T) (lf : LayoutFacts v) extends StepEnv L lf where
  tys : TermTys v
  machines : PerMachine (MachineEnv L) v.machines
  events : FoundColl L T (.list v.event) [v.event]
  commandContexts : ∀ x ∈ v.commands, Found L (Ty.commandContext v.data v.caller x.payload)
  afters : ∀ x ∈ v.commands, Found L (Ty.after v.data v.caller x.payload)
  commandResults : ∀ x ∈ v.commands, Found L (Ty.result (.list v.event) x.rejection)
  queryContexts : ∀ q ∈ v.queries, Found L (Ty.queryContext v.data v.caller q.payload)
  ownCommandContexts : ∀ x ∈ v.ownCommands, Found L (Ty.ownCommandContext v.data x.payload)
  ownAfters : ∀ x ∈ v.ownCommands, Found L (Ty.ownAfter v.data x.payload)
  ownCommandResults : ∀ x ∈ v.ownCommands, Found L (Ty.result (.list v.event) x.rejection)
  ownQueryContexts : ∀ q ∈ v.ownQueries, Found L (Ty.ownQueryContext v.data q.payload)
  ownTys : ∀ t ∈ (L.ownsOf v.event).flatMap OwnKey.stepTys, Found L t
  responseΓs : ∀ sh ∈ lf.shapes, Found L (.tuple sh.responseΓ)
  ensuresΓs : ∀ sh ∈ lf.shapes, Found L (.tuple sh.ensuresΓ)
  datatypes : List Datatype
  hdatatypes : L.datatypes? lf.table = some datatypes
  owners : Owners L v.event v.declared
  ownEntries : PerItem (OwnEntry L P v tys) (L.ownsOf v.event)
  responses : PerItem (ResponseDefs L) lf.shapes
  code : HandlerCodes L v tys
  inputs : InputsCoded L lf
  init : SymState L v
  applyContext : Found L (Ty.applyContext v.data)
  reactions : v.reactions ≠ [] → ReactionsEnv L T v.data v.event
  callerEq : v.commands ≠ [] ∨ v.queries ≠ [] → DefOf (eqFn L T v.caller)

/-- The service's parts, built from `st`. Its errors are the layout's first gap, or every handler's gap in the order the
service lists them, then each input type's and the initial state's, then the apply and reaction contexts' and the caller
equality's: check prints them. -/
def ServiceParts.of (L : Layout) (P : List (AnySite T)) (v : ServiceV T) (tys : TermTys v) (lf : LayoutFacts v) :
    B (Except (List EncodeGaps) (ServiceParts L P v lf)) := ExceptT.run do
  let s ← ExceptT.mk (singleB (StepEnv.of L lf))
  let es ← single (FoundColl.of L T (.list v.event) [v.event])
  let cs ← single (Found.all L T (fun x => Ty.commandContext v.data v.caller x.payload) v.commands)
  let afs ← single (Found.all L T (fun x => Ty.after v.data v.caller x.payload) v.commands)
  let rs ← single (Found.all L T (fun x => Ty.result (.list v.event) x.rejection) v.commands)
  let qs ← single (Found.all L T (fun q => Ty.queryContext v.data v.caller q.payload) v.queries)
  let ocs ← single (Found.all L T (fun x => Ty.ownCommandContext v.data x.payload) v.ownCommands)
  let oafs ← single (Found.all L T (fun x => Ty.ownAfter v.data x.payload) v.ownCommands)
  let ors ← single (Found.all L T (fun x => Ty.result (.list v.event) x.rejection) v.ownCommands)
  let oqs ← single (Found.all L T (fun q => Ty.ownQueryContext v.data q.payload) v.ownQueries)
  let os ← single (Found.all L T id ((L.ownsOf v.event).flatMap OwnKey.stepTys))
  let as ← single (Found.all L T (fun sh => .tuple sh.responseΓ) lf.shapes)
  let ns ← single (Found.all L T (fun sh => .tuple sh.ensuresΓ) lf.shapes)
  let ow ← single (Owners.of L v.event v.declared)
  match hd : L.datatypes? lf.table with
  | some dts => do
    let (((((hc, ms), oes), rds), ic, s0), (ac, rx), ce) ← ExceptT.mk (bothAll (bothAll (bothAll (bothAll (bothAll
      (HandlerCodes.of L v tys)
      (machineEnvs L tys.data tys.event v.machines tys.keys))
      (PerItem.ofMemAllB fun key _ => OwnEntry.of L P v tys key))
      (PerItem.ofMemAllB fun sh h => ResponseDefs.of L sh (tys.shapes sh (lf.mem_shapes h))))
      (bothAll (pure (InputsCoded.check L lf)) (singleB (needO (initGap L v) (initState L lf)))))
      (bothAll (pure (both (single (Found.of L T (Ty.applyContext v.data))) (ReactionsEnv.of L T v.data v.event v.reactions)))
        (callerEqOf L T v)))
    pure ⟨s, tys, ms, es, cs, afs, rs, qs, ocs, oafs, ors, oqs, os, as, ns, dts, hd, ow, oes, rds, hc, ic.down, s0, ac,
      rx, ce⟩
  | none => throw [(EncodeGap.layout (.type v.data) : EncodeGaps)]

/-- The caller equality, where admission reads it, compares callers in every table after. -/
theorem callerEqOf_made (L : Layout) (v : ServiceV T) (st : Interning) :
    MadeAll st (callerEqOf L T v st) fun X ce => ∀ h M, EqOk T M L X v.caller (ce h) := by
  unfold callerEqOf
  split
  · rename_i hn
    rw [List.isEmpty_iff, List.isEmpty_iff] at hn
    exact MadeAll.pure fun _ _ _ _ h => absurd h (by simp [hn.1, hn.2])
  · exact MadeAll.map (MadeAll.singleB ((MadeOk.forall_models fun M => eqFn_made (M := M) v.caller st).mono
      fun _ _ _ h _ M => (h M).2))

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v}

/-- What the service's parts built in `X` mean: the defaults' and the initial state's terms are built there, and each
definition means its function there. -/
structure ServiceParts.Ok (X : TermTable) (p : ServiceParts L P v lf) : Prop where
  dflt : p.dflt.Valid X
  pdflt : p.pdflt.Valid X
  code : p.code.Ok X
  machines : ∀ q ∈ p.machines.toSigma, q.2.Ok X
  ownEntries : ∀ q ∈ p.ownEntries.toSigma, q.2.Ok X
  responses : ∀ q ∈ p.responses.toSigma, q.2.Ok X
  init : p.init.Valid X ∧ ∀ M, StateRel X M L lf p.init (Step.State.init v)
  callerEq : ∀ h M, EqOk T M L X v.caller (p.callerEq h)

theorem ServiceParts.of_made (L : Layout) (P : List (AnySite T)) (v : ServiceV T) (tys : TermTys v)
    (lf : LayoutFacts v) (st : Interning) :
    MadeAll st (ServiceParts.of L P v tys lf st) fun X p => p.Ok X := by
  unfold ServiceParts.of
  refine MadeAll.bindE (MadeAll.singleB (StepEnv.of_made L lf st)) fun s st1 _ hs => ?_
  repeat refine MadeAll.bindE (MadeAll.ofExcept (P := fun _ _ => True) fun _ _ _ _ => trivial) fun _ _ _ _ => ?_
  split
  · refine MadeAll.bindE (MadeAll.bothAll (MadeAll.bothAll (MadeAll.bothAll (MadeAll.bothAll (MadeAll.bothAll
      (HandlerCodes.of_made tys _)
      fun st' _ => machineEnvs_made L tys.data tys.event v.machines tys.keys st')
      fun st' _ => PerItem.ofMemAllB_made (P := fun X (key : OwnKey) (e : OwnEntry L P v tys key) => e.Ok X) _
        fun key _ st'' _ => OwnEntry.of_made tys key st'')
      fun st' _ => PerItem.ofMemAllB_made (P := fun X (sh : PendingShape T v.event) (rd : ResponseDefs L sh) => rd.Ok X) _
        fun sh h st'' _ => ResponseDefs.of_made sh (tys.shapes sh (lf.mem_shapes h)) st'')
      fun st' _ => MadeAll.bothAll (MadeAll.pure (P := fun _ _ => True) fun _ _ _ _ => trivial)
        fun st'' _ => MadeAll.singleB (MadeOk.needO (initState_made lf st'')))
      fun st' _ => MadeAll.bothAll (MadeAll.pure (P := fun _ _ => True) fun _ _ _ _ => trivial)
        fun st'' _ => callerEqOf_made L v st'') fun a _ hle ha => ?_
    obtain ⟨⟨⟨⟨⟨hc, ms⟩, oes⟩, rds⟩, ic, s0⟩, ⟨ac, rx⟩, ce⟩ := a
    refine MadeAll.pureE fun X hX => ?_
    have hA := ha X hX
    exact ⟨(hs X (by le_chain)).1, (hs X (by le_chain)).2, hA.1.1.1.1.1, hA.1.1.1.1.2, hA.1.1.1.2, hA.1.1.2,
      hA.1.2.2, hA.2.2⟩
  · exact MadeAll.throwE

end

/-- A service's environment: its parts, built once from the empty table, and the table they are built in. -/
structure ServiceEnv (L : Layout) (P : List (AnySite T)) (v : ServiceV T) (lf : LayoutFacts v)
    extends ServiceParts L P v lf where
  tab : TermTable
  ok : toServiceParts.Ok tab

/-- The service's environment, or its parts' gaps (`ServiceParts.of`). -/
def ServiceEnv.of (L : Layout) (P : List (AnySite T)) (v : ServiceV T) (tys : TermTys v) (lf : LayoutFacts v) :
    Except (List EncodeGaps) (ServiceEnv L P v lf) :=
  match h : ServiceParts.of L P v tys lf Interning.empty with
  | (.ok p, st) => .ok ⟨p, st.tab, by
      have hm := (ServiceParts.of_made L P v tys lf Interning.empty).here
      rw [h] at hm
      exact hm p rfl⟩
  | (.error e, _) => .error e

def ServiceEnv.owns {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (key : OwnKey) (hk : key ∈ L.ownsOf v.event) : OwnEntry L P v senv.tys key :=
  senv.ownEntries.find key hk

theorem ServiceEnv.owns_ok {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v}
    (senv : ServiceEnv L P v lf) (key : OwnKey) (hk : key ∈ L.ownsOf v.event) : (senv.owns key hk).Ok senv.tab :=
  senv.ok.ownEntries _ (PerItem.find_mem _ key hk)

def ServiceEnv.own {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    {key : OwnKey} (hk : key ∈ L.ownsOf v.event) {t : Ty} (ht : t ∈ key.stepTys) : Found L t :=
  senv.ownTys t (List.mem_flatMap.2 ⟨key, hk, ht⟩)

end Tazuna.Smt
