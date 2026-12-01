import Tazuna.Smt.Layout
import Tazuna.Ir.Canonical
import Tazuna.Ir.Content
import Tazuna.Smt.PendingStarts
import Tazuna.Smt.Bounds

/-! The layout of a service's scripts, derived from its program and bounds (`Layout.ofService`), with nothing to state
by hand. Its kinds of effect are the request shapes the pending table already uses (`requestShapes`, so the two
cannot drift) and, for own commands and queries, each send's handle with its `on_answer` site; its datatypes are
those of every expression type of the code the service runs (`scopeFuns`, and the globals and kept functions that code
reaches) and of the step's own types; a table type gets the slots its creates bound (`boundSlots`), a bag `items`, and
every collection at least the longest literal of the service's code that writes its items, each count with the bound
it comes from (`stepSlots`). Another service's code adds nothing, so a service's scripts and lines are the same
whatever else the spec holds. The order puts each datatype after the ones its fields use, as SMT-LIB's declarations
need. `ofService_has` proves every one of those types has its datatypes, so the step environment is found
(`stepEnv_ofService`). -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- The types a site captures and computes with. -/
def _root_.Tazuna.Ir.AnySite.tys (s : AnySite) : List Ty := s.1 ++ Expr.tys s.source.body

/-- A shape's `ensures` site by its id. -/
def _root_.Tazuna.Ir.Ensures.key {i o : Ty} : {j : Option Ty} →
    Ensures (fun t => (Γ : List Ty) × DataSite Γ t) i o j → Ensures (fun _ => SiteKey) i o j
  | _, .command => .command
  | _, .query s => .query ⟨s.2.site, s.1⟩

/-- The kind of effect of a request shape: its variant's key, the sites by their ids. -/
def _root_.Tazuna.Ir.RequestShape.key {e : Ty} (sh : RequestShape e) : EffectKey :=
  ⟨e, sh.name, sh.input, sh.output, sh.rejection, sh.ensures.key, ⟨sh.onAnswer.site, sh.answerΓ⟩⟩

/-- The own kinds of effect that a command or query handle makes, of each event type `es` lists for a query, one per
`on_answer` site of its type. Check rejects a send of a command or query the service does not list
(`Checked.sends`), so every kind of a checked service's layout names one it lists. -/
def ownKeys (es : List Ty) (P : List AnySite) (h : HandleSite) : List OwnKey :=
  match h with
  | .command (some n) _ e c i j =>
    (sitesOf P (Ty.fn [Ty.result Ty.nil j] (.list e))).map fun s => .command e n c i j ⟨s.2.site, s.1⟩
  | .query (some n) _ c i o => es.flatMap fun e =>
    (sitesOf P (Ty.fn [o] (.list e))).map fun s => .query e n c i o ⟨s.2.site, s.1⟩
  | _ => []

/-- The types a step of the service codes beyond its program's expressions: the state's, the input's, what
`StepEnv` looks up, and the tuple of each sender's key, which a start writes whether or not a request has a shape. -/
def stepTys (v : ServiceV) : List Ty :=
  [v.records, v.event, v.caller, Ty.origin v.caller, Ty.option (.dsl .effect [v.event]), pendingTable (shapes v), .tuple []] ++
    v.machines.map (·.table) ++ v.machines.map (fun m => .tuple [m.key])

/-- What the layout builder reads of a program beyond the service: each site's content digest (`Content.digests`). -/
structure ProgramParts where
  content : List (SiteId × String)

def _root_.Tazuna.Ir.Defs.parts {G : List Ty} (defs : Defs G) : ProgramParts :=
  ⟨Content.digests defs⟩

-- `reachSites`, `reachTys` and `reachLits` are irreducible: elaborating a type that holds the layout
-- (`CheckedService`) would otherwise unfold every function of the service.
/-- The kept functions a step of the service can meet: those its functions (`rootFuns`) write, or a global they read
writes. Another service's are none of them. -/
@[irreducible] def reachSites (v : ServiceV) : List AnySite := (rootFuns v).flatMap (·.2.uses sitesC)

/-- The functions the service's scripts run within the bounds `b`: the service's own (`rootFuns`) and each create's
table function. -/
def scopeFuns (v : ServiceV) (b : BoundsV v.records) : List AnyClosure :=
  rootFuns v ++ b.creates.map (·.table.any)

/-- The types the service's scripts compute with within `b`: each function's captured values' and every node's of the
function and of the globals it reads (`tysC`). -/
@[irreducible] def reachTys (v : ServiceV) (b : BoundsV v.records) : List Ty :=
  (scopeFuns v b).flatMap fun r => r.2.Γ ++ r.2.uses tysC

/-- The type and length of every list literal the service's functions write, or a global they read writes, so no
other service's literal and no model's changes the service's slots. -/
@[irreducible] def reachLits (v : ServiceV) : List (Ty × Nat) := (rootFuns v).flatMap (·.2.uses litsC)

/-- The event types an effect of the service can have a kind of: the service's first, then each whose list a site the
service can meet (`reachSites`) of one argument returns, as an `on_answer` does. -/
def eventTys (v : ServiceV) : List Ty :=
  dedupBy (fun a b => (Ty.same a b).isSome)
    (v.event :: (reachSites v).filterMap fun ⟨_, t, _⟩ => match t with | .fn [_] (.list e) => some e | _ => none)

/-- The sites of `P` a send's `on_answer` can be at. -/
def _root_.Tazuna.Ir.SendSite.sitesIn (w : SendSite) (P : List AnySite) : List AnySite :=
  match w.site with
  | some s => P.filter (·.source.site == s)
  | none => P

/-- The own kinds a send can make in a function that uses the sites `P` and the handles `H`. -/
def _root_.Tazuna.Ir.SendSite.keys (es : List Ty) (P : List AnySite) (H : List HandleSite) (w : SendSite) : List OwnKey :=
  (w.handlesIn H).flatMap (ownKeys es (w.sitesIn P))

-- `Content.digests` lists every site of the program, so the empty digest is never read.
set_option linter.tazuna.silentDefault false in
/-- The text a kind of effect sorts by: its name, its types as content (`Ty.unindexed`, not by where the program
declares them) and its sites (each by its captured types, ordinal and content digest, not by the name of the function
that writes it), so the layout's order, and with it every variant number in a script, follows what the kinds are and
not the order the program's functions are elaborated in, what they are called or which module declares a type. Two
sites of one ordinal in two functions tell apart by their content. Kinds whose text is the same differ only in the
function that writes the site, so they run the same code on the same captures, and only between them does the
program's order decide the variant numbers. -/
def _root_.Tazuna.Ir.SiteKey.order (content : List (SiteId × String)) (a : SiteKey) : String :=
  Canonical.tys (a.Γ.map Ty.unindexed) (Canonical.siteId a.site "") ++ (content.lookup a.site).getD "" ++ " "

/-- A command's missing `ensures` site sorts as `-`, before every site's text. -/
def _root_.Tazuna.Ir.Ensures.order (content : List (SiteId × String)) {i o : Ty} :
    {j : Option Ty} → Ensures (fun _ => SiteKey) i o j → String
  | _, .command => "-"
  | _, .query s => s.order content

def _root_.Tazuna.Smt.EffectKey.order (content : List (SiteId × String)) (k : EffectKey) : String :=
  s!"{k.name.length}:{k.name} " ++ Canonical.ty k.event.unindexed (Canonical.ty k.input.unindexed
    (Canonical.ty k.output.unindexed (Canonical.tys (k.rejection.toList.map Ty.unindexed) ""))) ++
    k.ensures.order content ++ " " ++ k.answer.order content

def _root_.Tazuna.Ir.OwnKey.order (content : List (SiteId × String)) : OwnKey → String
  | .command e n c i j a =>
    s!"command {n.length}:{n} " ++ Canonical.tys ([e, c, i, j].map Ty.unindexed) "" ++ a.order content
  | .query e n c i o a => s!"query {n.length}:{n} " ++ Canonical.tys ([e, c, i, o].map Ty.unindexed) "" ++ a.order content

/-- The kinds of effect of the service's scripts, from the program it came from, before any datatype: those whose
fields are data with sorts, so every datatype of the layout has one. An own kind is what one send of a function of
the step makes: the handle it names with the `on_answer` site it writes (`SendSite`), so a reaction that sends two
commands, each with its own `on_answer`, has two kinds, not four; a handle no step function sends has none. -/
def Layout.kindsOf (p : ProgramParts) (v : ServiceV) : Layout :=
  { effects := byName (EffectKey.order p.content) (dedupBy EffectKey.same (((eventTys v).flatMap fun e =>
      (requestShapesAt v.declared e (reachSites v)).map (·.key)).filter fun k => Ty.sorteds k.fields && (Ty.tuple k.fields).isData)),
    owns := byName (OwnKey.order p.content) (dedupBy OwnKey.same (((rootFuns v).flatMap fun r =>
        let ss := r.2.uses sitesC
        let hs := r.2.uses handlesC
        (rootSends r).flatMap (SendSite.keys (eventTys v) ss hs)).filter
      fun k => Ty.sorteds k.fields && (Ty.tuple k.fields).isData)) }

/-- The own kinds that sends naming their handle and writing their `on_answer` in place make. Any other kind of the
layout comes only from a send that stands for every handle or site of its type (`SendSite.handlesIn`, `sitesIn`). -/
def Layout.exactOwns (v : ServiceV) : List OwnKey :=
  (rootFuns v).flatMap fun r =>
    let ss := r.2.uses sitesC
    let hs := r.2.uses handlesC
    ((rootSends r).filter fun w => w.handles.isSome && w.site.isSome).flatMap (SendSite.keys (eventTys v) ss hs)

/-- The types the step's encoders build beyond the state's: contexts, functions' results, rules, event and effect
lists, answers, own commands' answers, and the inputs, whose terms a run's script declares. They are listed after the program's types, which already hold them where a
function of the program has them, so the layout keeps its order. -/
def useTys (v : ServiceV) (K : Layout) : List Ty :=
  [Ty.rules, .list v.event, Ty.applyCtx v.records, Ty.option (.point .ms)] ++
    v.reactions.flatMap (fun _ => [Ty.reactionCtx v.records, .list (.dsl .effect [v.event])]) ++
    v.machines.flatMap (fun m => [Ty.machineCtx m.key m.state v.records, Ty.next m.state, Ty.option (Ty.timer m.state),
      .bag m.key, Ty.timerCtx m.key m.state v.records]) ++
    v.commands.flatMap (fun x => [Ty.ctx v.records x.input v.caller, Ty.result (.list v.event) x.rejection, x.input]) ++
    v.queries.flatMap (fun q => [Ty.queryCtx v.records q.input v.caller, q.output, q.input]) ++
    v.subscribes.map (·.event) ++
    (shapes v).map (fun sh => answerTy sh.output sh.rejection) ++
    K.owns.flatMap fun
      | .command _ _ _ _ j a => [Ty.nil, Ty.result Ty.nil j, .tuple a.Γ]
      | .query _ _ _ _ _ a => [.tuple a.Γ]

mutual
/-- The lists, bags and tables a value of the type can hold, the type itself first. -/
def Ty.collections : Ty → List Ty
  | .list a => .list a :: Ty.collections a
  | .bag a => .bag a :: Ty.collections a
  | .table k w => .table k w :: Ty.collections k ++ Ty.collections w
  | .tuple ts => Ty.collectionsOf ts
  | .adt _ _ vs => Ty.collectionsOfAlts vs
  | _ => []
def Ty.collectionsOf : List Ty → List Ty
  | [] => []
  | t :: ts => Ty.collections t ++ Ty.collectionsOf ts
def Ty.collectionsOfAlts : List (List Ty) → List Ty
  | [] => []
  | ts :: vs => Ty.collectionsOf ts ++ Ty.collectionsOfAlts vs
end

/-- The types of the values a step takes from outside or keeps: the records, the caller, each command's and query's
input, each answer and subscribed event, and each machine's key and state. A list of a type none of them holds is
built only by literals, so its longest literal bounds it. -/
def heldTys (v : ServiceV) : List Ty :=
  v.records :: v.caller :: v.commands.map (·.input) ++ v.queries.map (·.input) ++
    (shapes v).map (fun sh => answerTy sh.output sh.rejection) ++ v.subscribes.map (·.event) ++
    v.machines.flatMap fun m => [m.key, m.state]

/-- Whether a value the service takes from outside or keeps can hold a collection of the type. -/
def _root_.Tazuna.Ir.ServiceV.holds (v : ServiceV) (t : Ty) : Bool :=
  (Ty.collectionsOf (heldTys v)).any fun u => (Ty.same u t).isSome

/-- The bound of the spec a type's slots come from, as a bounds line names it. -/
inductive SlotSource where
  | creates
  | othersAtMost
  | longestLiteral

def SlotSource.name : SlotSource → String
  | .creates => "creates"
  | .othersAtMost => "others_at_most"
  | .longestLiteral => "longest literal"

/-- The larger of two slot counts with the bound it comes from, the first on a tie. -/
def SlotSource.max (a b : Nat × SlotSource) : Nat × SlotSource := if a.1 < b.1 then b else a

theorem SlotSource.max_fst (a b : Nat × SlotSource) : (SlotSource.max a b).1 = Max.max a.1 b.1 := by
  simp only [SlotSource.max]; split <;> omega

/-- The slots of a type with the bound they come from: its bound's (`creates` where a create bounds the table, else
`others_at_most`); a list a held value can hold (`heldTys`) `others_at_most`, any other list none; for a machine's
instance table at least its instances bag's (`others_at_most`, or a longer literal of the keys), as it holds an
instance per key of the bag; and at least the longest literal that writes its items. A records table of the same
type shares its datatype. -/
def stepSlots (v : ServiceV) (b : BoundsV v.records) (lits : List (Ty × Nat)) (t : Ty) : Nat × SlotSource :=
  let bound : Nat × SlotSource := match t with
    | .table k w =>
      let own := (boundSlots b (.table k w),
        if b.creates.any (·.bounds (.table k w)) then SlotSource.creates else .othersAtMost)
      if v.machines.any (fun m => (Ty.same m.table (.table k w)).isSome) then
        SlotSource.max (SlotSource.max own (b.itemsNat, .othersAtMost)) (longestLit lits (.bag k), .longestLiteral)
      else own
    | .list a => if v.holds (.list a) then (b.itemsNat, .othersAtMost) else (0, .longestLiteral)
    | t => (boundSlots b t, .othersAtMost)
  SlotSource.max bound (longestLit lits t, .longestLiteral)

/-- The slot count of each type in the service's layout (`stepSlots`). -/
abbrev stepCount (v : ServiceV) (b : BoundsV v.records) (lits : List (Ty × Nat)) (t : Ty) : Nat :=
  (stepSlots v b lits t).1

/-- The layout of the service's scripts within the bounds `b`, from the program it came from: the datatypes of the
types with sorts. -/
def Layout.ofParts (p : ProgramParts) (v : ServiceV) (b : BoundsV v.records) : Layout :=
  Layout.addTys (stepCount v b (reachLits v)) (Layout.kindsOf p v)
    ((stepTys v ++ reachTys v b ++ useTys v (Layout.kindsOf p v)).filter Ty.sortable)

/-- The layout of the service's scripts within the bounds `b`, from the program `defs` it came from. -/
abbrev Layout.ofService {G : List Ty} (defs : Defs G) (v : ServiceV) (b : BoundsV v.records) : Layout :=
  Layout.ofParts defs.parts v b

theorem hasWiths_mem {L : Layout} {D : Dsl → List Ty → Prop} : {ts : List Ty} → Layout.HasWiths L D ts →
    ∀ t ∈ ts, Layout.HasWith L D t
  | _ :: _, ⟨h, _⟩, _, .head _ => h
  | _ :: _, ⟨_, h⟩, t, .tail _ ht => hasWiths_mem h t ht

/-- Every step type and every expression type of the code the service runs that has a sort has its datatypes in the
service's layout. -/
theorem ofService_has {G : List Ty} (defs : Defs G) (v : ServiceV) (b : BoundsV v.records) :
    ∀ t ∈ (stepTys v ++ reachTys v b ++ useTys v (Layout.kindsOf defs.parts v)).filter Ty.sortable,
      (Layout.ofService defs v b).Has t :=
  hasWiths_mem (Layout.addTys_has _ _ _)

theorem find_of_has_option {L : Layout} {e : Ty} (h : L.Has (Ty.option (.dsl .effect [e]))) :
    (L.find? (.dsl .effect [e])).isSome = true ∧ (L.find? (Ty.option (.dsl .effect [e]))).isSome = true :=
  ⟨h.1.1.1.2, h.2⟩

theorem collD_of_has_table {L : Layout} {k w : Ty} (h : L.Has (.table k w)) : ∃ x, collD L (.table k w) [k, w] = .ok x := by
  obtain ⟨-, -, ht, hc⟩ := h
  obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hc
  obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 ht
  exact ⟨(d, n, dt), by simp [collD, Layout.coll?_of hd hdt, need]⟩

/-- Every datatype of the layout holds the slots `S` gives its type, and its kinds of effect are `K`'s. -/
def Slotted (S : Ty → Nat) (K L : Layout) : Prop := (∀ p ∈ L.types, p.2 = S p.1) ∧ L.effects = K.effects ∧ L.owns = K.owns

/-- `S` gives no slots to a type that is no collection, as the builder pushes those. -/
def NoSlots (S : Ty → Nat) : Prop := ∀ t, (∀ u, t ≠ .bag u) → (∀ u, t ≠ .list u) → (∀ k w, t ≠ .table k w) → S t = 0

theorem slotted_push {S : Ty → Nat} {K L : Layout} (h : Slotted S K L) (t : Ty) (n : Nat) (hn : n = S t) :
    Slotted S K (L.push t n) := by
  unfold Layout.push; split
  · exact h
  · refine ⟨fun p hp => ?_, h.2⟩
    rcases List.mem_append.1 hp with hp | hp
    · exact h.1 p hp
    · simp only [List.mem_singleton] at hp; subst hp; exact hn

section
variable {S : Ty → Nat} {K : Layout} {dsl : Layout → Dsl → List Ty → Layout}

mutual
theorem slotted_addTyWith (hS : NoSlots S) (hd : ∀ L k a, Slotted S K L → Slotted S K (dsl L k a)) :
    (L : Layout) → Slotted S K L → (t : Ty) → Slotted S K (Layout.addTyWith S dsl L t)
  | L, h, .tuple ts => slotted_push (slotted_addTysWith hS hd L h ts) _ _ (hS _ (by simp) (by simp) (by simp)).symm
  | L, h, .adt i a vs =>
    slotted_push (slotted_addTyssWith hS hd L h vs) _ _ (hS _ (by simp) (by simp) (by simp)).symm
  | L, h, .id => slotted_push h _ _ (hS _ (by simp) (by simp) (by simp)).symm
  | L, h, .list t =>
    slotted_push (slotted_push (slotted_addTyWith hS hd L h t) _ _ (hS _ (by simp) (by simp) (by simp)).symm) _ _ rfl
  | L, h, .bag t =>
    slotted_push (slotted_push (slotted_addTyWith hS hd L h t) _ _ (hS _ (by simp) (by simp) (by simp)).symm) _ _ rfl
  | L, h, .table k v =>
    slotted_push (slotted_push (slotted_addTyWith hS hd _ (slotted_addTyWith hS hd L h k) v) _ _
      (hS _ (by simp) (by simp) (by simp)).symm) _ _ rfl
  | L, h, .fn ps r => slotted_addTyWith hS hd _ (slotted_addTysWith hS hd L h ps) r
  | L, h, .dsl k a => hd L k a h
  | _, h, .int | _, h, .str | _, h, .point _ | _, h, .param _ | _, h, .span | _, h, .bool => h
theorem slotted_addTysWith (hS : NoSlots S) (hd : ∀ L k a, Slotted S K L → Slotted S K (dsl L k a)) :
    (L : Layout) → Slotted S K L → (ts : List Ty) → Slotted S K (Layout.addTysWith S dsl L ts)
  | _, h, [] => h
  | L, h, t :: ts => slotted_addTysWith hS hd _ (slotted_addTyWith hS hd L h t) ts
theorem slotted_addTyssWith (hS : NoSlots S) (hd : ∀ L k a, Slotted S K L → Slotted S K (dsl L k a)) :
    (L : Layout) → Slotted S K L → (vs : List (List Ty)) → Slotted S K (Layout.addTyssWith S dsl L vs)
  | _, h, [] => h
  | L, h, ts :: vs => slotted_addTyssWith hS hd _ (slotted_addTysWith hS hd L h ts) vs
end

end

theorem slotted_fold {S : Ty → Nat} {K : Layout} (hS : NoSlots S) : (fss : List (List Ty)) → (L : Layout) →
    Slotted S K L → Slotted S K (fss.foldl (fun L fs => Layout.addTysWith S (fun L _ _ => L) L fs) L)
  | [], _, h => h
  | fs :: fss, L, h => slotted_fold hS fss _ (slotted_addTysWith hS (fun _ _ _ h => h) L h fs)

theorem effectSlots_kinds (S : Ty → Nat) {K L : Layout} (he : L.effects = K.effects) (ho : L.owns = K.owns) :
    Layout.effectSlots S L = Layout.effectSlots S K := by
  have : L.effectFields = K.effectFields := by
    funext e; simp [Layout.effectFields, Layout.effectsOf, Layout.ownsOf, he, ho]
  funext t
  unfold Layout.effectSlots
  split <;> simp [this]

/-- Every datatype `addTys` adds holds the slots its type gets, so a layout built from a layout without datatypes
gives each type the slots of the slot function. -/
theorem slotted_addTys {S : Ty → Nat} {L : Layout} (hS : NoSlots (Layout.effectSlots S L))
    (h : Slotted (Layout.effectSlots S L) L L) (ts : List Ty) :
    Slotted (Layout.effectSlots S L) L (Layout.addTys S L ts) := by
  unfold Layout.addTys
  refine slotted_addTysWith hS ?_ L h ts
  intro L' k a h'
  split
  · rename_i e
    show Slotted _ _ (Layout.addEffect (Layout.effectSlots S L') L' e)
    rw [effectSlots_kinds S h'.2.1 h'.2.2]
    exact slotted_push (slotted_fold hS _ _ h') _ _ (hS (.dsl .effect [e]) (by simp) (by simp) (by simp)).symm
  · exact h'

theorem count_of_slotted {S : Ty → Nat} {K L : Layout} (h : Slotted S K L) {t : Ty} (hf : (L.find? t).isSome = true) :
    L.count t = S t := by
  obtain ⟨⟨d, n⟩, hx⟩ := Option.isSome_iff_exists.1 hf
  simp only [Layout.count, hx]
  simp only [Layout.find?_eq, Option.map_eq_some_iff] at hx
  obtain ⟨⟨⟨u, m⟩, j⟩, hfind, he⟩ := hx
  cases he
  have hs := List.find?_some hfind
  simp only at hs
  have hu := eq_of_same hs
  subst hu
  exact h.1 _ (List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some hfind))

theorem stepCount_plain (v : ServiceV) (b : BoundsV v.records) (lits : List (Ty × Nat)) {t : Ty}
    (ht : ∀ k w, t ≠ .table k w) (hl : ∀ a, t ≠ .list a) (hb : ∀ a, t ≠ .bag a) : stepCount v b lits t = 0 := by
  cases t with
  | table k w => exact absurd rfl (ht k w)
  | list a => exact absurd rfl (hl a)
  | bag a => exact absurd rfl (hb a)
  | _ => rfl

/-- A type the service's layout holds gets the slots of `stepCount`. -/
theorem ofService_count {G : List Ty} (defs : Defs G) (v : ServiceV) (b : BoundsV v.records) {t : Ty}
    (hf : ((Layout.ofService defs v b).find? t).isSome = true) :
    (Layout.ofService defs v b).count t =
      Layout.effectSlots (stepCount v b (reachLits v)) (Layout.kindsOf defs.parts v) t := by
  have hS : NoSlots (Layout.effectSlots (stepCount v b (reachLits v)) (Layout.kindsOf defs.parts v)) := by
    intro t hb hl ht
    cases t with
    | bag u => exact absurd rfl (hb u)
    | list u => exact absurd rfl (hl u)
    | table k w => exact absurd rfl (ht k w)
    | _ => simp [Layout.effectSlots, stepCount_plain v b (reachLits v) ht hl hb]
  exact count_of_slotted (slotted_addTys hS (And.intro (fun p hp => nomatch hp) ⟨rfl, rfl⟩) _) hf

theorem stepCount_table_ge (v : ServiceV) (b : BoundsV v.records) (lits : List (Ty × Nat)) (k w : Ty) :
    boundSlots b (.table k w) ≤ stepCount v b lits (.table k w) := by
  simp only [stepCount, stepSlots, SlotSource.max_fst]; split <;> simp only [SlotSource.max_fst] <;> omega

/-- A machine's instance table has at least the slots of its instances bag. -/
theorem stepCount_instances (v : ServiceV) (b : BoundsV v.records) (lits : List (Ty × Nat)) {k w : Ty}
    (h : v.machines.any (fun m => (Ty.same m.table (.table k w)).isSome) = true) :
    stepCount v b lits (.bag k) ≤ stepCount v b lits (.table k w) := by
  simp only [stepCount, stepSlots, h, ↓reduceIte, SlotSource.max_fst, boundSlots, Ty.itemList, longestLit]
  omega

/-- Every create's bound fits the slots of its table type in the service's layout, so asserting the creates of a
state loses no state within them. -/
theorem atMost_le_count {G : List Ty} (defs : Defs G) (v : ServiceV) (b : BoundsV v.records) {c : CreateV v.records}
    (hc : c ∈ b.creates) (hf : ((Layout.ofService defs v b).find? (.table c.key c.value)).isSome = true) :
    c.atMostNat ≤ (Layout.ofService defs v b).count (.table c.key c.value) := by
  rw [ofService_count defs v b hf]
  exact Nat.le_trans (atMost_le_slots b c hc) (stepCount_table_ge v b _ _ _)

end Tazuna.Smt
