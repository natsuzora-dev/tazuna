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
  dflt : Term (L.sort (.dsl .request [v.event]))
  hdflt : requestDefault L T v.event = some dflt
  pdflt : Term (L.sort (pendingEntry T))
  hpdflt : defaultT L lf.table (pendingEntry T) = some pdflt
  optMs : Found L (Ty.option (.point .ms))
  requests : RequestKeys L v.event

def StepEnv.of (L : Layout) {v : ServiceV T} (lf : LayoutFacts v) : Except EncodeGaps (StepEnv L lf) :=
  match hE : L.find? (.dsl .request [v.event]), hPE : L.find? (pendingEntry T),
    hT : collD L lf.table (pendingTable T) [.dsl .fresh [], pendingEntry T], hdflt : requestDefault L T v.event,
    hpdflt : defaultT L lf.table (pendingEntry T) with
  | some (dE, nE), some (dP, nP), .ok (dT, nT, dtT), some dflt, some pdflt => do
    pure ⟨dE, nE, hE, dP, nP, hPE, dT, nT, dtT, hT, dflt, hdflt, pdflt, hpdflt, ← Found.of L T (Ty.option (.point .ms)),
      RequestKeys.of L v.event⟩
  | none, _, _, _, _ => .error (lacks T (.dsl .request [v.event]))
  | _, none, _, _, _ => .error (lacks lf.table (pendingEntry T))
  | _, _, .error r, _, _ => .error r
  | _, _, _, none, _ => .error (lacks T (.dsl .request [v.event]))
  | _, _, _, _, none => .error (lacks lf.table (pendingEntry T))

/-- Each machine's environment, its handlers defined: every machine's errors, not only the first's. -/
def machineEnvs (L : Layout) {d e : Ty} (hd : d.termCoded = true) (he : e.termCoded = true) :
    (ms : List (MachineV T d e)) → (∀ m ∈ ms, m.key.termCoded = true) →
    Except (List EncodeGaps) (PerMachine (MachineEnv L) ms)
  | [], _ => .ok .nil
  | m :: ms, hk => (fun p => .cons p.1 p.2) <$>
    both (do
        let (mc, ck) ← both (MachineCode.of L hd he m) (MachineChecks.of L m)
        single (MachineEnv.of L hd he m (hk m (by simp)) mc ck))
      (machineEnvs L hd he ms fun m' h => hk m' (by simp [h]))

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
    (sh : OwnShape v key) → Except EncodeGaps (sh.Code L × Term .bool)
  | .command x hx .. => CommandCode.of L x (tys.ownCommands x hx)
  | .query x hx .. => QueryCode.of L x (tys.ownQueries x hx)

/-- The definition of an own kind's `on_response`: its site's, applied to the command's result or the query's. -/
abbrev OwnShape.Response (L : Layout) {v : ServiceV T} {key : OwnKey} : OwnShape v key → Type
  | .command x _ Γ _ _ => SiteDef T L Γ [Ty.result Ty.nil x.rejection] (.list v.event)
  | .query x _ Γ _ _ => SiteDef T L Γ [x.result] (.list v.event)

def OwnShape.respond (L : Layout) {v : ServiceV T} {key : OwnKey} (tys : TermTys v) :
    (sh : OwnShape v key) → Except EncodeGaps (sh.Response L)
  | .command _ _ _ site _ => site.define L rfl rfl
  | .query x hx _ site _ => site.define L (by simp [(tys.ownQueries x hx).2]) rfl

/-- An own kind the service sends: its shape, its handlers' codes, and its `on_response`'s definition, each encoded
once. -/
structure OwnEntry (L : Layout) (P : List (AnySite T)) (v : ServiceV T) (tys : TermTys v) (key : OwnKey) where
  shape : OwnShape v key
  shape_eq : ownShape v P key = some shape
  code : Defined (shape.code L tys)
  onResponse : Defined (shape.respond L tys)

def OwnEntry.of (L : Layout) (P : List (AnySite T)) (v : ServiceV T) (tys : TermTys v) (key : OwnKey) :
    Except (List EncodeGaps) (OwnEntry L P v tys key) :=
  match h : ownShape v P key with
  | some sh => (fun (c, r) => ⟨sh, h, c, r⟩) <$> both (Defined.of (sh.code L tys)) (Defined.of (sh.respond L tys))
  | none => .error [(EncodeGap.layout (.externalKind key.name.name) : EncodeGaps)]

theorem responseTy_termCoded {o : Ty} (h : o.termCoded = true) : (j : Option Ty) → (responseTy o j).termCoded = true
  | some _ => rfl
  | none => h

/-- A request's `ensures` defined once, if it has one. -/
def _root_.Tazuna.Ir.ExternalShape.ensuresDefine (L : Layout) {e : Ty} (sh : ExternalShape T e)
    (hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true) :
    Except EncodeGaps (Option ((Γ : List Ty) × SiteDef T L Γ [sh.payload, responseTy sh.result sh.rejection] .bool)) :=
  match sh.ensures.get? with
  | none => .ok none
  | some ⟨Γ, es⟩ => (fun d => some ⟨Γ, d⟩) <$> es.define L (by simp [hsh.1, responseTy_termCoded hsh.2]) rfl

/-- A pending request's response handlers, each defined once: its `on_response` and its `ensures`. -/
structure ResponseDefs (L : Layout) {e : Ty} (sh : PendingShape T e) where
  hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true
  onResponse : Defined (sh.onResponse.define L (by simp [responseTy_termCoded hsh.2]) rfl)
  ensures : Defined (sh.ensuresDefine L hsh)

def ResponseDefs.of (L : Layout) {e : Ty} (sh : PendingShape T e) (hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true) :
    Except (List EncodeGaps) (ResponseDefs L sh) :=
  (fun (o, n) => ⟨hsh, o, n⟩) <$>
    both (Defined.of (sh.onResponse.define L (by simp [responseTy_termCoded hsh.2]) rfl)) (Defined.of (sh.ensuresDefine L hsh))

def lacksType (T : TypeTable) (t : Ty) : EncodeGap :=
  if !t.embeddable T then .unencodable (.unsortable t) else .layout (.type t)

/-- A type of a step input's values that the layout `L` codes: `L` holds it under `T`, it has SMT values, and its
tables' keys are keyable, so every atoms check of its values has terms (`atomsOf`). -/
def TyCoded (L : Layout) (T : TypeTable) (t : Ty) : Prop :=
  L.Has T t ∧ t.embeddable T = true ∧ t.keysKeyable T = true

instance {L : Layout} {T : TypeTable} {t : Ty} : Decidable (TyCoded L T t) := by
  unfold TyCoded; infer_instance

/-- The atoms check `W` of the value `x` of a coded type. -/
def atomsOf {L : Layout} {T : TypeTable} {t : Ty} (h : TyCoded L T t) (W : AtomCheck) (x : Term (L.sort t)) : Term .bool :=
  (atomsT L W T t x).get (atomsT_isSome t h.1 h.2.1 (fun _ => h.2.2) x)

theorem atomsOf_eq {L : Layout} {T : TypeTable} {t : Ty} (h : TyCoded L T t) (W : AtomCheck) (x : Term (L.sort t)) :
    atomsT L W T t x = some (atomsOf h W x) :=
  (Option.some_get _).symm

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
    SymInput L v lf n → Term .bool
  | .command i caller payload => andT (atomsOf h.caller .wf caller) (atomsOf (h.command i) .wf payload)
  | .query i caller payload => andT (atomsOf h.caller .wf caller) (atomsOf (h.query i) .wf payload)
  | .response k _ to value => andT (.le (.int 0) to) (atomsOf (h.response k) .wf value)
  | .event i value => atomsOf (h.event i) .wf value
  | .clock advance => .le (.int 0) advance
  | .timer j k => atomsOf (h.key j) .wf k

theorem SymInput.wf_eq {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (h : InputsCoded L lf) :
    (inp : SymInput L v lf n) → inp.wf L = some (inp.wfT h)
  | .command i caller payload => by rw [SymInput.wf, atomsOf_eq h.caller, atomsOf_eq (h.command i)]; rfl
  | .query i caller payload => by rw [SymInput.wf, atomsOf_eq h.caller, atomsOf_eq (h.query i)]; rfl
  | .response k _ to value => by rw [SymInput.wf, atomsOf_eq (h.response k)]; rfl
  | .event i value => by rw [SymInput.wf, atomsOf_eq (h.event i)]; rfl
  | .clock _ => rfl
  | .timer j k => by rw [SymInput.wf, atomsOf_eq (h.key j)]; rfl

section
variable (L : Layout) {P : List (AnySite T)}

/-- The collection of type `c` holding the items, in its slots, with the default items in the free ones; none when
they do not fit. -/
def collT (T : TypeTable) (c : Ty) (item : List Ty) (xs : List (SlotItems (item.map L.sort)))
    (hs : L.sort c = .dt (L.dtOf c) := by rfl) : Option (Term (L.sort c)) := do
  let (_, n, dt) ← L.coll? c item
  let dflt ← (defaultItems L T item).toOption
  if xs.length ≤ n then
    some ((slotsTerm (L.dtOf c) dt
      (xs.map (Term.bool true, ·) ++ List.replicate (n - xs.length) (Term.bool false, dflt))).cast hs.symm)
  else none

def initState {v : ServiceV T} (lf : LayoutFacts v) : Option (SymState L v) := do
  let r ← embedT (T := T) L v.data (Ty.up _ v.data_isStructureFree v.initial)
  let p ← collT L lf.table (pendingTable T) [.dsl .fresh [], pendingEntry T] []
  let tables ← tablesOf v.machines
  pure ⟨r, .int 0, .int 0, .int 0, p, tables⟩
where
  tablesOf : (ms : List (MachineV T v.data v.event)) → Option (PerMachine (fun m => Term (L.sort m.table)) ms)
    | [] => some .nil
    | m :: ms => (collT L T m.table [m.key, m.state] []).bind fun t => (tablesOf ms).map (.cons t)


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
    Except (List EncodeGaps) (v.commands ≠ [] ∨ v.queries ≠ [] → Defined (eqFn L T v.caller)) :=
  if h : v.commands.isEmpty ∧ v.queries.isEmpty then .ok fun h' => absurd h' (by simp_all [List.isEmpty_iff])
  else (fun e _ => e) <$> Defined.of (eqFn L T v.caller)

structure ServiceEnv (L : Layout) (P : List (AnySite T)) (v : ServiceV T) (lf : LayoutFacts v) extends StepEnv L lf where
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
  init : Defined (need (initGap L v) (initState L lf))
  applyContext : Found L (Ty.applyContext v.data)
  reactions : v.reactions ≠ [] → ReactionsEnv L T v.data v.event
  callerEq : v.commands ≠ [] ∨ v.queries ≠ [] → Defined (eqFn L T v.caller)

/-- The service's environment: its layout's parts, each of its handlers defined, its input types coded, and its
initial state. Its errors are the layout's first gap, or every handler's gap in the order the service lists them, then
each input type's and the initial state's, then the apply and reaction contexts' and the caller equality's: check prints them. -/
def ServiceEnv.of (L : Layout) (P : List (AnySite T)) (v : ServiceV T) (tys : TermTys v) (lf : LayoutFacts v) :
    Except (List EncodeGaps) (ServiceEnv L P v lf) := do
  let s ← single (StepEnv.of L lf)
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
    let (((((hc, ms), oes), rds), ic, s0), (ac, rx), ce) ← both (both (both (both (both (HandlerCodes.of L v tys)
      (machineEnvs L tys.data tys.event v.machines tys.keys))
      (PerItem.ofMemAll fun key _ => OwnEntry.of L P v tys key))
      (PerItem.ofMemAll fun sh h => ResponseDefs.of L sh (tys.shapes sh (lf.mem_shapes h))))
      (both (InputsCoded.check L lf) (Defined.of (need (initGap L v) (initState L lf)))))
      (both (both (single (Found.of L T (Ty.applyContext v.data))) (ReactionsEnv.of L T v.data v.event v.reactions))
        (callerEqOf L T v))
    pure ⟨s, tys, ms, es, cs, afs, rs, qs, ocs, oafs, ors, oqs, os, as, ns, dts, hd, ow, oes, rds, hc, ic.down, s0, ac,
      rx, ce⟩
  | none => .error [(EncodeGap.layout (.type v.data) : EncodeGaps)]

def ServiceEnv.owns {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (key : OwnKey) (hk : key ∈ L.ownsOf v.event) : OwnEntry L P v senv.tys key :=
  senv.ownEntries.find key hk

def ServiceEnv.own {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    {key : OwnKey} (hk : key ∈ L.ownsOf v.event) {t : Ty} (ht : t ∈ key.stepTys) : Found L t :=
  senv.ownTys t (List.mem_flatMap.2 ⟨key, hk, ht⟩)

end Tazuna.Smt
