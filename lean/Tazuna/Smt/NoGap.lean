import Tazuna.Smt.CheckedState
import Tazuna.Smt.Kept
import Tazuna.Ir.TyWithin

namespace Tazuna.Smt

variable {T : Ir.Program} {W : Ir.NodeRef → Prop}

open Tazuna.Ir BuildE

/-- The gap is of a construct with no terms (no layout gap), and each place it names is one of the spec's. -/
def EncodeGap.Placed (W : NodeRef → Prop) : EncodeGap → Prop
  | .unencodable _ pl => ∀ ref ∈ pl, W ref
  | .layout _ => False


def EncodeGaps.Reportable (W : NodeRef → Prop) (g : EncodeGaps) : Prop := ∀ r ∈ g.toList, r.Placed W

theorem reportable_one {r : EncodeGap} (h : r.Placed W) : (r : EncodeGaps).Reportable W := by
  intro r' hr; simp only [EncodeGaps.toList, List.mem_singleton] at hr; subst hr; exact h

/-- The encoding has terms where `p` holds of them, or each gap it meets is reportable. -/
def Sound (W : NodeRef → Prop) {α : Type} (p : α → Prop) : Except EncodeGaps α → Prop
  | .ok a => p a
  | .error r => r.Reportable W

section
variable {α β : Type} {p : α → Prop} {q : β → Prop}

/-- A definition's error is its gaps. -/
theorem errorsOf_single {x : Except EncodeGaps α} (h : Sound W p x) :
    ∀ r ∈ errorsOf (single x), r.Reportable W := by
  intro r hr
  cases x with
  | ok _ => cases hr
  | error r' => simp only [single, Except.mapError, errorsOf, List.mem_singleton] at hr; subst hr; exact h

theorem reportable_append {a b : EncodeGaps} (ha : a.Reportable W) (hb : b.Reportable W) :
    EncodeGaps.Reportable W ⟨a.first, a.rest ++ b.toList⟩ := by
  intro r hr
  have hr' : r = a.first ∨ r ∈ a.rest ∨ r ∈ b.toList := by
    simpa only [EncodeGaps.toList, List.mem_cons, List.mem_append] using hr
  rcases hr' with rfl | hr | hr
  · exact ha _ (List.mem_cons_self ..)
  · exact ha _ (List.mem_cons_of_mem _ hr)
  · exact hb _ hr

theorem sound_mono {x : Except EncodeGaps α} {p' : α → Prop} (hx : Sound W p x) (h : ∀ a, p a → p' a) :
    Sound W p' x := by
  cases x with
  | error r => exact hx
  | ok a => exact h a hx

theorem sound_placed {x : Except EncodeGaps α} {pl : NodeRef} (hpl : W pl) (hx : Sound W p x) :
    Sound W p (x.mapError (EncodeGaps.at pl)) := by
  cases x with
  | ok a => exact hx
  | error g =>
    intro r hr
    simp only [EncodeGaps.at, EncodeGaps.toList, List.mem_cons, List.mem_map] at hr
    have key : ∀ r', r' ∈ g.toList → (r'.at pl).Placed W := fun r' hr' => by
      have h := hx r' hr'
      cases r' with
      | unencodable l o =>
        cases o with
        | none => exact fun _ hr => Option.some.inj hr ▸ hpl
        | some _ => exact h
      | layout _ => exact h
    rcases hr with rfl | ⟨r', hr', rfl⟩
    · exact key _ (List.mem_cons_self ..)
    · exact key _ (List.mem_cons_of_mem _ hr')

theorem sound_need {r : EncodeGap} {o : Option α} (h : o = none → r.Placed W) :
    Sound W (fun a => o = some a) (need r o) := by
  cases o with
  | none => exact reportable_one (h rfl)
  | some a => rfl

end

section
variable {t : TermTable} {F G H : TermTable → Type} {p : {u : TermTable} → F u → Prop} {q : {u : TermTable} → G u → Prop}

/-- A build has a value where `p` holds of it, or each gap it meets is reportable. -/
def SoundG (W : NodeRef → Prop) (p : {u : TermTable} → F u → Prop) (x : BuildE t F) : Prop := Sound W p x.val

/-- Each gap a build meets is reportable. -/
abbrev GapsOk (W : NodeRef → Prop) (x : BuildE t F) : Prop := SoundG W (fun _ => True) x

theorem soundG_bind {x : BuildE t F} {k : {u : TermTable} → t.Le u → F u → BuildE u G} (hx : SoundG W p x)
    (hk : ∀ {u} (h : t.Le u) (a : F u), p a → SoundG W q (k h a)) : SoundG W q (bindE x k) := by
  rcases x with ⟨u, h, e | a⟩
  · exact hx
  · exact hk h a hx

theorem soundG_after {x : Build t F} {k : {u : TermTable} → t.Le u → F u → BuildE u G}
    (hk : ∀ {u} (h : t.Le u) (a : F u), SoundG W q (k h a)) : SoundG W q (x.bind k) := hk x.le x.val

theorem soundG_build {x : Build t F} {k : {u : TermTable} → t.Le u → F u → BuildE u G}
    (hk : ∀ {u} (h : t.Le u) (a : F u), SoundG W q (k h a)) : SoundG W q (bindE (ofG x) k) := hk x.le x.val

theorem soundG_ofG {x : Build t F} (h : p x.val) : SoundG W p (ofG x) := h

theorem soundG_pure {a : F t} (h : p a) : SoundG W p (.pure (.ok a) : BuildE t F) := h

theorem soundG_gap {r : EncodeGap} (h : r.Placed W) : SoundG W p (.pure (.error r) : BuildE t F) :=
  reportable_one h

theorem soundG_mono {x : BuildE t F} {p' : {u : TermTable} → F u → Prop} (hx : SoundG W p x)
    (h : ∀ {u} (a : F u), p a → p' a) :
    SoundG W p' x := sound_mono hx h

theorem soundG_look {α : Type} {P : α → Prop} {x : Except EncodeGaps α} {k : (a : α) → x = .ok a → BuildE t G}
    (hx : Sound W P x)
    (hk : ∀ a h, P a → SoundG W q (k a h)) : SoundG W q (look x k) := by
  cases x with
  | ok a => exact hk a rfl hx
  | error e => exact hx

theorem soundG_needs {P : Prop} [Decidable P] {r : EncodeGap} {k : P → BuildE t F} (hr : r.Placed W)
    (hk : ∀ h, SoundG W p (k h)) : SoundG W p (needs P r k) := by
  unfold needs; split
  · exact hk _
  · exact soundG_gap hr

theorem soundG_termOf {L : Layout} {a : Ty} {c : CodeIn L a t} {k : TmIn t (L.sort a) → BuildE t F}
    (hk : ∀ x, SoundG W p (k x)) : SoundG W p (termOf c k) := soundG_needs nofun fun _ => hk _

theorem soundG_orGap {r : EncodeGap} {o : Option (Make F)} (h : o.isSome) : GapsOk W (orGap r o : BuildE t F) := by
  cases o with
  | none => cases h
  | some b => exact trivial

theorem soundG_orGap_of {r : EncodeGap} {o : Option (Make F)} (h : o = none → r.Placed W) :
    GapsOk W (orGap r o : BuildE t F) := by
  cases o with
  | none => exact soundG_gap (h rfl)
  | some b => exact trivial

theorem gapsOk_sure {α : Type} {P : TermTable → α → Prop} {x : BuildE t fun _ => α} {p : α → Prop} {h : KeepsOk x P}
    (hx : SoundG (F := fun _ => α) W (fun a => p a) x) :
    GapsOk W (sure x h) := by
  rcases x with ⟨u, hu, e | a⟩
  · exact hx
  · exact trivial

theorem soundG_placed {x : BuildE t F} {pl : NodeRef} (hpl : W pl) (hx : SoundG W p x) :
    SoundG W p (placed pl x) :=
  sound_placed hpl hx

theorem soundG_both {x : BuildE t F} {y : {u : TermTable} → t.Le u → BuildE u G}
    {k : {u v : TermTable} → t.Le u → F u → u.Le v → G v → BuildE v H} {s : {u : TermTable} → H u → Prop}
    (hx : SoundG W p x)
    (hy : ∀ {u} (h : t.Le u), SoundG W q (y h))
    (hk : ∀ {u v} (h : t.Le u) (a : F u) (h' : u.Le v) (b : G v), p a → q b → SoundG W s (k h a h' b)) :
    SoundG W s (bothE x y k) := by
  rcases x with ⟨u, h, r⟩
  suffices ∀ z : BuildE u G, SoundG W q z → SoundG W s (z.bind fun h' b => match r, b with
      | .ok a, .ok b => k h a h' b
      | .error e, .ok _ => .pure (.error e)
      | .ok _, .error e => .pure (.error e)
      | .error e1, .error e2 => .pure (.error ⟨e1.first, e1.rest ++ e2.toList⟩)) from this _ (hy h)
  rintro ⟨v, h', r'⟩ hy
  cases r <;> cases r'
  · exact reportable_append hx hy
  · exact hx
  · exact hy
  · exact hk h _ h' _ hx hy

/-- What holds of a value wherever a build gives one, joined with the build's own claim. -/
theorem soundG_and {x : BuildE t F} {p' : {u : TermTable} → F u → Prop} (hx : SoundG W p x)
    (h : KeepsOk x fun _ a => p' a) :
    SoundG W (fun a => p a ∧ p' a) x := by
  rcases x with ⟨u, hu, e | a⟩
  · exact hx
  · exact ⟨hx, h u (.refl _) a rfl⟩

theorem SoundG.keeps {x : BuildE t F} (hx : SoundG W p x) : KeepsOk x fun _ a => p a := by
  rcases x with ⟨u, hu, e | a⟩
  · exact fun _ _ _ h => nomatch h
  · exact fun _ _ _ h => by cases h; exact hx

end

section
variable {t : TermTable} {α β : Type} {P : TermTable → α → Prop} {Q : TermTable → β → Prop} {F G : TermTable → Type}

theorem mem_errorsOf_map {f : α → β} {x : Except (List EncodeGaps) α} {r : EncodeGaps} (h : r ∈ errorsOf (f <$> x)) : r ∈ errorsOf x := by
  rwa [errorsOf_map] at h

/-- Every gap a report collects is one check reports. -/
def AllReported (W : NodeRef → Prop) (x : Report t F) : Prop := ∀ r ∈ errorsOf x.val, r.Reportable W

theorem allReported_pure {e : Except (List EncodeGaps) (F t)} (h : ∀ r ∈ errorsOf e, r.Reportable W) :
    AllReported W (.pure e) := h

theorem allReported_one {p : {u : TermTable} → F u → Prop} {x : BuildE t F} (hx : SoundG W p x) :
    AllReported W (.one x) :=
  errorsOf_single hx

theorem errorsOf_defined {p : α → Prop} {x : Except EncodeGaps α} (hx : Sound W p x) :
    ∀ r ∈ errorsOf (Defined.of x), r.Reportable W := by
  cases x with
  | ok a => exact fun _ h => nomatch h
  | error e => exact errorsOf_single (x := .error e) (p := p) hx

theorem allReported_check {x : Except (List EncodeGaps) α} (h : ∀ r ∈ errorsOf x, r.Reportable W) :
    AllReported W (Report.check (t := t) x) := by
  cases x <;> exact h

theorem allReported_andThen {x : Report t F} {k : {u : TermTable} → t.Le u → F u → Report u G} (hx : AllReported W x)
    (hk : ∀ {u} (h : t.Le u) a, AllReported W (k h a)) : AllReported W (x.andThen k) := by
  rcases x with ⟨u, h, e | a⟩
  · exact hx
  · exact hk h a

theorem allReported_build {x : Build t F} {k : {u : TermTable} → t.Le u → F u → Report u G}
    (hk : ∀ {u} (h : t.Le u) a, AllReported W (k h a)) : AllReported W (x.bind k) := hk x.le x.val

theorem allReported_look {p : α → Prop} {x : Except EncodeGaps α} {k : α → Report t F} (hx : Sound W p x)
    (hk : ∀ a, p a → AllReported W (k a)) : AllReported W (.look x k) := by
  cases x with
  | ok a => exact hk a hx
  | error e => exact errorsOf_single (x := .error e) (p := p) hx

theorem allReported_both [Stays P] {x : Report t (In P)} {y : {u : TermTable} → t.Le u → Report u (In Q)} (hx : AllReported W x)
    (hy : ∀ {u} (h : t.Le u), AllReported W (y h)) : AllReported W (x.both y) := by
  intro r hr
  replace hr := mem_errorsOf_map hr
  rw [errorsOf_both, List.mem_append] at hr
  exact hr.elim (hx r) (hy _ r)

theorem reportable_of {x : Report t F} {r : EncodeGaps} (hr : r ∈ errorsOf x.val) (hx : AllReported W x) :
    r.Reportable W := hx r hr

theorem allReported_ofMemAll {β : α → Type} {P : TermTable → (x : α) → β x → Prop} [∀ x, Stays fun X b => P X x b] : {xs : List α} → {t : TermTable} →
    {f : {u : TermTable} → t.Le u → (x : α) → x ∈ xs → Report u (In fun X b => P X x b)} →
    (∀ {u} (h : t.Le u) x hx, AllReported W (f h x hx)) → AllReported W (Report.ofMemAll f)
  | [], _, _, _ => fun _ h => nomatch h
  | _ :: _, _, _, h => fun r hr => by
    replace hr := mem_errorsOf_map hr
    rw [errorsOf_both, List.mem_append] at hr
    exact hr.elim (h _ _ _ r) (allReported_ofMemAll (fun _ y _ => h _ y _) r)

end

/-- A type an encoding may meet: in the layout where the solver has a sort for it. -/
abbrev Avail (L : Layout) (T : TypeTable) (t : Ty) : Prop := t.sorted T = true → L.Has T t

section
variable {T : TypeTable} {L : Layout}

theorem sorted_of_find (hL : SortedLayout L T) {t : Ty} {x : Nat × Nat} (h : L.find? t = some x) : t.sorted T = true := by
  simp only [Layout.find?_eq, Option.map_eq_some_iff] at h
  obtain ⟨⟨⟨u, m⟩, j⟩, hfind, -⟩ := h
  have hs := List.find?_some hfind
  have hu := eq_of_same (by simpa using hs)
  subst hu
  exact hL.types _ (List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some hfind))

theorem lacks_placed {t : Ty} (hs : t.sorted T = false) : (lacks T t).Placed W := by
  simp only [lacks, hs]
  exact nofun

theorem sound_lacks {α : Type} {t : Ty} {o : Option α} (ha : Avail L T t) (hf : L.Has T t → o.isSome = true) :
    Sound W (fun a => o = some a) (need (lacks T t) o) :=
  sound_need fun ho => lacks_placed (Bool.eq_false_iff.2 fun hs => by have := hf (ha hs); simp [ho] at this)

theorem has_of_find (hL : SortedLayout L T) {t : Ty} (ha : Avail L T t) {x : Nat × Nat} (h : L.find? t = some x) : L.Has T t :=
  ha (sorted_of_find hL h)

end

section
variable (W : NodeRef → Prop) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T)))
    (H : List HandleSite)

def ClosureOk (t : Ty) (c : ClosureCode) : Prop := ∃ s ∈ sitesOf P t, s.2.source.1 = c.key.site ∧ s.1 = c.key.Γ

def Declares (h : HandleSite) : Prop :=
  ds.any (fun xd => h.declaredBy h.handle xd.2) = true

def DslOk : (k : Dsl) → (a : List Ty) → DslCode L k a → Prop
  | .closure, [t], c => ClosureOk P t c
  | .closure, _, _ => True
  | .externalCommand, [i, o, j], n => Declares ds (.externalCommand n i o j)
  | .externalCommand, _, _ => True
  | .externalQuery, [i, o], (n, c) => Declares ds (.externalQuery n i o) ∧ ClosureOk P (.fn [i, o] .bool) c
  | .externalQuery, _, _ => True
  | .command, [r, e, c, i, j], n => .command n r e c i j ∈ H
  | .command, _, _ => True
  | .query, [r, c, i, o], n => .query n r c i o ∈ H
  | .query, _, _ => True
  | .ownCommand, [r, e, i, j], n => .ownCommand n r e i j ∈ H
  | .ownCommand, _, _ => True
  | .ownQuery, [r, i, o], n => .ownQuery n r i o ∈ H
  | .ownQuery, _, _ => True
  | .callers, _, _ => True
  | k, a, _ => Avail L T (.dsl k a)

mutual
/-- A code is fit to encode with: its type is available, a function's every call is sound with fit results, and a
named dsl code names a declared or covered site. -/
def CodeOk : (a : Ty) → (coded L a).Code → Prop
  | .fn ps r, f => ∀ (t : TermTable) (ht : f.ok t) (xs : CodesIn L ps t), CodesOk ps xs.val → Avail L T r →
      SoundG W (fun o => CodeOk r o.1.val) (f.run ht xs)
  | .dsl k a, c => DslOk L P ds H k a c
  | .int, _ => Avail L T .int
  | .span, _ => Avail L T .span
  | .bool, _ => Avail L T .bool
  | .str, _ => Avail L T .str
  | .point u, _ => Avail L T (.point u)
  | .id, _ => Avail L T .id
  | .param i, _ => Avail L T (.param i)
  | .list t, _ => Avail L T (.list t)
  | .bag t, _ => Avail L T (.bag t)
  | .tuple ts, _ => Avail L T (.tuple ts)
  | .adt i a, _ => Avail L T (.adt i a)
  | .table k v, _ => Avail L T (.table k v)
def CodesOk : (ts : List Ty) → (codeds L ts).Code → Prop
  | [], () => True
  | t :: ts, (c, cs) => CodeOk t c ∧ CodesOk ts cs
end

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite}

theorem codeOk_term : {a : Ty} → a.termCoded = true → Avail L T a →
    (c : (coded L a).Code) → CodeOk W L P ds H a c
  | .fn .., h, _, _ => by simp [Ty.termCoded] at h
  | .dsl k a, h, ha, _ => by cases k <;> first | exact ha | simp [Ty.termCoded, Dsl.coding] at h
  | .int, _, ha, _ | .str, _, ha, _ | .point _, _, ha, _ | .id, _, ha, _ | .param _, _, ha, _ | .list _, _, ha, _ | .bag _, _, ha, _
  | .tuple _, _, ha, _ | .adt .., _, ha, _ | .table .., _, ha, _ | .span, _, ha, _ | .bool, _, ha, _ => ha

theorem avail_of_term : {a : Ty} → a.termCoded = true →
    {c : (coded L a).Code} → CodeOk W L P ds H a c → Avail L T a
  | .fn .., h, _, _ => by simp [Ty.termCoded] at h
  | .dsl k a, h, _, ha => by cases k <;> first | exact ha | simp [Ty.termCoded, Dsl.coding] at h
  | .int, _, _, ha | .str, _, _, ha | .point _, _, _, ha | .id, _, _, ha | .param _, _, _, ha | .list _, _, _, ha | .bag _, _, _, ha
  | .tuple _, _, _, ha | .adt .., _, _, ha | .table .., _, _, ha | .span, _, _, ha | .bool, _, _, ha => ha

theorem codesOk_terms : {ts : List Ty} → termsCoded ts → (∀ a ∈ ts, Avail L T a) → (cs : (codeds L ts).Code) →
    CodesOk W L P ds H ts cs
  | [], _, _, _ => trivial
  | _ :: _, h, ha, cs => ⟨codeOk_term (h _ (.head _)) (ha _ (.head _)) cs.1,
      codesOk_terms (fun a hm => h a (.tail _ hm)) (fun a hm => ha a (.tail _ hm)) cs.2⟩

section
variable {t : TermTable}

theorem codeOk_placed {pl : NodeRef} (hpl : W pl) : {a : Ty} →
    {c : CodeIn L a t} → CodeOk W L P ds H a c.val →
    CodeOk W L P ds H a (CodeIn.placed pl a c).val
  | .fn _ _, _, h => fun u ht xs hxs ha => soundG_placed hpl (h u ht xs hxs ha)
  | .dsl _ _, _, h | .list _, _, h | .int, _, h | .str, _, h | .tuple _, _, h | .adt .., _, h
  | .param _, _, h | .bag _, _, h | .table .., _, h | .point _, _, h | .id, _, h | .span, _, h | .bool, _, h => h

theorem codesOk_append : {a b : List Ty} → (xs : CodesIn L a t) → (ys : CodesIn L b t) → CodesOk W L P ds H a xs.val →
    CodesOk W L P ds H b ys.val → CodesOk W L P ds H (a ++ b) (CodesIn.append xs ys).val
  | [], _, _, _, _, h => h
  | _ :: _, _, xs, ys, h, h' => ⟨h.1, codesOk_append xs.tl ys h.2 h'⟩

theorem codeOk_var : {Γ : List Ty} → {a : Ty} → (v : Var Γ a) → (σ : CodesIn L Γ t) → CodesOk W L P ds H Γ σ.val →
    CodeOk W L P ds H a (lookupVar v σ).val
  | _ :: _, _, .here, _, h => h.1
  | _ :: _, _, .there v, σ, h => codeOk_var v σ.tl h.2

/-- A code whose results are terms is fit where each gap of its calls is reportable. -/
theorem codeOk_closed {ps : List Ty} {r : Ty} {f : {u : TermTable} → CodesIn L ps u → BuildE u (CondIn L r)}
    (h : ∀ {u} (xs : CodesIn L ps u), CodesOk W L P ds H ps xs.val → Avail L T r → GapsOk W (f xs))
    (hr : r.termCoded = true := by rfl) : CodeOk W L P ds H (.fn ps r) (closed (t := t) f).val :=
  fun _ _ xs hxs ha => soundG_mono (h xs hxs ha) fun o _ => codeOk_term hr ha o.1.val

end
end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite}

theorem avail_int {T : TypeTable} : Avail L T .int := fun _ => by simp only [Layout.HasWith]
theorem avail_str {T : TypeTable} : Avail L T .str := fun _ => by simp only [Layout.HasWith]

end

def DslDefaults (L : Layout) (T : TypeTable) (D : Dsl → List Ty → Prop)
    (dsl : (k : Dsl) → (a : List Ty) → Option (Make (TmIn · (L.sort (.dsl k a))))) (fx : Bool) : Prop :=
  ∀ k a, (Ty.dsl k a).sorted T = true → (fx = false → (Ty.dsl k a).isStructureFree T = true) → D k a → (dsl k a).isSome

theorem mapMemP_isSome {α : Type} : {xs : List α} →
    {f : (x : α) → x ∈ xs → Option (Make fun t => (s : SmtSort) × TmIn t s)} →
    (∀ x hx, (f x hx).isSome) → (G.mapMemP xs f).isSome
  | [], _, _ => rfl
  | x :: xs, f, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h x List.mem_cons_self)
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1
      (mapMemP_isSome (f := fun y hy => f y (List.mem_cons_of_mem _ hy)) fun y hy => h y _)
    simp [G.mapMemP, hb, hbs]

section
variable {T : TypeTable} {L : Layout} {D : Dsl → List Ty → Prop}
    {dsl : (k : Dsl) → (a : List Ty) → Option (Make (TmIn · (L.sort (.dsl k a))))}
  {fx : Bool}

/-- `defaultsWith` of types each of which has a default (the induction hypothesis of `defaultWith_isSome`). -/
theorem defaultsWith_isSome_of {ts : List Ty} (h : ∀ t ∈ ts, (G.defaultWith L dsl T t).isSome) :
    (G.defaultsWith L dsl T ts).isSome :=
  mapMemP_isSome fun t ht => by simpa using h t ht

theorem defaultWith_isSome (hd : DslDefaults L T D dsl fx) : (t : Ty) → Layout.HasWith L D T t → t.sorted T = true →
    (fx = false → t.isStructureFree T = true) → (G.defaultWith L dsl T t).isSome
  | .int, _, _, _ | .point _, _, _, _ | .str, _, _, _ | .span, _, _, _ | .bool, _, _, _ => by simp [G.defaultWith]
  | .adt i a, hh, hs, hx => by
    obtain ⟨hv, hf⟩ := Layout.HasWith_adt.1 hh
    simp only [Ty.sorted_adt, List.all_eq_true] at hs
    have hx' : fx = false → ∀ v ∈ TypeDecl.altsAt T i a, ∀ t ∈ v.tys, t.isStructureFree T = true :=
      fun h => Ty.isStructureFree_adt_iff.1 (hx h)
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hf
    obtain ⟨fs, hfs⟩ := Option.isSome_iff_exists.1 (onFirst_of (P := fun (o : Option (Make ArgsIn)) => o.isSome)
      (d := some fun _ => .pure .nil) (xs := TypeDecl.altsAt T i a)
      (f := fun a0 _ => G.mapMemP a0.tys fun u _ => (G.defaultWith L dsl T u).map fun b t =>
        (b t).bind fun _ x => .pure ⟨L.sort u, x⟩) rfl
      fun v hm => mapMemP_isSome fun t ht => by
        simpa using defaultWith_isSome hd t (hv v hm t ht) (hs v hm t ht) fun h => hx' h v hm t ht)
    rw [G.defaultWith]
    simp only [hp, Option.bind_eq_bind, Option.bind_some]
    rw [hfs]
    rfl
  | .tuple ts, hh, hs, hx => by
    obtain ⟨hv, hf⟩ := Layout.HasWith_tuple.1 hh
    simp only [Ty.sorted_tuple, Ty.sorteds_iff] at hs
    have hx' : fx = false → ∀ t ∈ ts, t.isStructureFree T = true :=
      fun h => Ty.isStructureFrees_iff.1 (by simpa using hx h)
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hf
    obtain ⟨fs, hfs⟩ := Option.isSome_iff_exists.1 (mapMemP_isSome (xs := ts)
      (f := fun u _ => (G.defaultWith L dsl T u).map fun b t =>
        (b t).bind fun _ x => .pure ⟨L.sort u, x⟩) fun t ht => by
        simpa using defaultWith_isSome hd t (hv t ht) (hs t ht) fun h => hx' h t ht)
    rw [G.defaultWith]
    simp only [hp, Option.bind_eq_bind, Option.bind_some]
    rw [hfs]
    rfl
  | .id, hh, _, _ => by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (Layout.HasWith_id.1 hh)
    simp [G.defaultWith, hp]
  | .bag t, hh, hs, hx => by
    obtain ⟨hv, ht, hf⟩ := Layout.HasWith_bag.1 hh
    obtain ⟨⟨d, n⟩, hd'⟩ := Option.isSome_iff_exists.1 hf
    obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 ht
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (defaultWith_isSome hd t hv (by simpa using hs) (by simpa using hx))
    rw [G.defaultWith]
    simp [Layout.coll?_of hd' hdt, he]
  | .list t, hh, hs, hx => by
    obtain ⟨hv, ht, hf⟩ := Layout.HasWith_list.1 hh
    obtain ⟨⟨d, n⟩, hd'⟩ := Option.isSome_iff_exists.1 hf
    obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 ht
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (defaultWith_isSome hd t hv (by simpa using hs) (by simpa using hx))
    rw [G.defaultWith]
    simp [Layout.coll?_of hd' hdt, he]
  | .table k w, hh, hs, hx => by
    obtain ⟨hk, hw, ht, hf⟩ := Layout.HasWith_table.1 hh
    simp only [Ty.sorted_table, Bool.and_eq_true] at hs
    have hx2 : fx = false → k.isStructureFree T = true ∧ w.isStructureFree T = true := fun h => by simpa using hx h
    obtain ⟨⟨d, n⟩, hd'⟩ := Option.isSome_iff_exists.1 hf
    obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 ht
    obtain ⟨ek, hek⟩ := Option.isSome_iff_exists.1 (defaultWith_isSome hd k hk hs.1 fun h => (hx2 h).1)
    obtain ⟨ew, hew⟩ := Option.isSome_iff_exists.1 (defaultWith_isSome hd w hw hs.2 fun h => (hx2 h).2)
    rw [G.defaultWith]
    simp [Layout.coll?_of hd' hdt, hek, hew]
  | .dsl k a, hD, hs, hx => by rw [G.defaultWith]; exact hd k a hs hx (Layout.HasWith_dsl.1 hD)
  | .fn .., _, hs, _ | .param _, _, hs, _ => by simp at hs
termination_by t => t.size T

theorem defaultsWith_isSome (hd : DslDefaults L T D dsl fx) (ts : List Ty) (hh : Layout.HasWiths L D T ts)
    (hs : Ty.sorteds T ts = true) (hx : fx = false → Ty.isStructureFrees T ts = true) :
    (G.defaultsWith L dsl T ts).isSome := by
  simp only [Ty.sorteds_iff] at hs
  exact defaultsWith_isSome_of fun t ht =>
    defaultWith_isSome hd t (hh t ht) (hs t ht) fun h => Ty.isStructureFrees_iff.1 (hx h) t ht

end

section
variable {T : TypeTable} {L : Layout}

theorem requestFields_sorted (hL : SortedLayout L T) {e : Ty} {fs : List Ty} (h : fs ∈ L.requestFields e) :
    Ty.sorteds T fs = true ∧ (Ty.tuple fs).isStructureFree T = true := by
  simp only [Layout.requestFields, Layout.externalsOf, Layout.ownsOf, List.mem_append, List.mem_map, List.mem_filter] at h
  rcases h with ⟨k, ⟨hk, -⟩, rfl⟩ | ⟨k, ⟨hk, -⟩, rfl⟩
  · exact hL.externals k hk
  · exact hL.owns k hk

theorem sorted_dsl_isStructureFree {k : Dsl} {a : List Ty} (h : (Ty.dsl k a).isStructureFree T = true) : k = .fresh := by
  simpa using h

theorem defaultT_isSome (hL : SortedLayout L T) {t : Ty} (h : L.Has T t) (hs : t.sorted T = true) :
    (G.defaultT L T t).isSome := by
  refine defaultWith_isSome (fx := true) ?_ t h hs (by simp)
  intro k a hks _ hD
  by_cases hk : ∃ e, k = .request ∧ a = [e]
  · obtain ⟨e, rfl, rfl⟩ := hk
    obtain ⟨hfs, hf⟩ := hD
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hf
    show (G.requestDefault L T e).isSome
    cases hh : L.firstRequestFields e with
    | none => simp [G.requestDefault, hp, hh]
    | some fs =>
      have hm : fs ∈ L.requestFields e := by
        rw [Layout.firstRequestFields_eq] at hh; exact List.mem_of_mem_head? hh
      obtain ⟨hso, hda⟩ := requestFields_sorted hL hm
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (defaultsWith_isSome (D := fun _ _ => True) (fx := false)
        (dsl := G.freshDefault L)
        (fun k a _ hx _ => by obtain rfl := sorted_dsl_isStructureFree (hx rfl); rfl)
        fs (hfs fs hm) hso (fun _ => by simpa using hda))
      simp [G.requestDefault, hp, hh, hq]
  · rw [Ty.sorted_dsl fun e he ha => hk ⟨e, he, ha⟩] at hks
    cases k <;> first | rfl | simp at hks

theorem defaultsS_isSome (hL : SortedLayout L T) : {item : List Ty} → (∀ t ∈ item, L.Has T t ∧ t.sorted T = true) →
    (G.defaultsS L T item).isSome
  | [], _ => rfl
  | t :: ts, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (defaultT_isSome hL (h t (by simp)).1 (h t (by simp)).2)
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 (defaultsS_isSome hL (item := ts) fun u hu => h u (by simp [hu]))
    simp [G.defaultsS, hb, hbs]

theorem gapsOk_foundDefault (hL : SortedLayout L T) {a : Ty} (h : L.Has T a) (hs : a.sorted T = true) {t : TermTable} :
    GapsOk W (orGap (lacks T a) (G.defaultT L T a) : BuildE t (TmIn · (L.sort a))) := soundG_orGap (defaultT_isSome hL h hs)

end

section
variable {T : TypeTable} {L : Layout} {t : TermTable}

structure Got (L : Layout) (T : TypeTable) (t : Ty) : Prop where
  has : L.Has T t
  sorted : t.sorted T = true

theorem got_of_find (hL : SortedLayout L T) {t : Ty} (ha : Avail L T t) {x : Nat × Nat} (h : L.find? t = some x) : Got L T t :=
  ⟨has_of_find hL ha h, sorted_of_find hL h⟩

theorem avail_of_got {t : Ty} (h : Got L T t) : Avail L T t := fun _ => h.1

theorem foundOf_sound (hL : SortedLayout L T) {t : Ty} (ha : Avail L T t)
    (hf : L.Has T t → (L.find? t).isSome = true) :
    Sound W (fun _ => Got L T t) (Found.of L T t) := by
  unfold Found.of; split
  · rename_i d n h; exact got_of_find hL ha h
  · rename_i h
    have := sound_lacks (W := W) (o := L.find? t) ha hf
    rw [h] at this; exact this

theorem tupleD_sound (hL : SortedLayout L T) {ts : List Ty} (ha : Avail L T (.tuple ts)) :
    Sound W (fun d => (∃ n, L.find? (.tuple ts) = some (d, n)) ∧ Got L T (.tuple ts)) (tupleD L T ts) := by
  unfold tupleD; split
  · rename_i d n h; exact ⟨⟨n, h⟩, got_of_find hL ha h⟩
  · rename_i h
    exact reportable_one (lacks_placed (Bool.eq_false_iff.2 fun hs => by
      have := (Layout.HasWith_tuple.1 (ha hs)).2; simp [h] at this))

theorem variant_sound (hL : SortedLayout L T) {a : Ty} (ha : Avail L T a)
    (hf : L.Has T a → (L.find? a).isSome = true) {k : Nat}
    {fs : ArgsIn t} {hs : L.sort a = .dt (L.dtOf a)} : GapsOk W (variant T a k fs hs) :=
  soundG_look (foundOf_sound hL ha hf) fun _ _ _ => soundG_ofG trivial

theorem has_adt {n : TypeName} {a : List Ty} (h : L.Has T (.adt n a)) : (L.find? (.adt n a)).isSome = true := (Layout.HasWith_adt.1 h).2
theorem has_tuple {ts : List Ty} (h : L.Has T (.tuple ts)) : (L.find? (.tuple ts)).isSome = true := (Layout.HasWith_tuple.1 h).2

theorem has_bag_coll {a : Ty} (h : L.Has T (.bag a)) :
    (L.find? (.bag a)).isSome = true ∧ (L.find? (.tuple [Ty.bool, a])).isSome = true :=
  ⟨(Layout.HasWith_bag.1 h).2.2, (Layout.HasWith_bag.1 h).2.1⟩

theorem has_list_coll {a : Ty} (h : L.Has T (.list a)) :
    (L.find? (.list a)).isSome = true ∧ (L.find? (.tuple [Ty.bool, a])).isSome = true :=
  ⟨(Layout.HasWith_list.1 h).2.2, (Layout.HasWith_list.1 h).2.1⟩

theorem has_table_coll {k v : Ty} (h : L.Has T (.table k v)) :
    (L.find? (.table k v)).isSome = true ∧ (L.find? (.tuple [Ty.bool, k, v])).isSome = true :=
  ⟨(Layout.HasWith_table.1 h).2.2.2, (Layout.HasWith_table.1 h).2.2.1⟩

theorem collD_sound (hL : SortedLayout L T) {c : Ty} {item : List Ty} (ha : Avail L T c)
    (hf : L.Has T c → (L.find? c).isSome = true ∧ (L.find? (.tuple (Ty.bool :: item))).isSome = true) :
    Sound W (fun r => L.find? c = some (r.1, r.2.1) ∧ Got L T c) (collD L T c item) := by
  unfold collD
  cases hc : L.coll? c item with
  | some r =>
    obtain ⟨d, n, dt⟩ := r
    have h := (Layout.coll?_eq.1 hc).1
    exact ⟨h, got_of_find hL ha h⟩
  | none =>
    exact reportable_one (lacks_placed (Bool.eq_false_iff.2 fun hs => by
      have := Layout.coll?_isSome.2 (hf (ha hs))
      rw [hc] at this; cases this))

theorem got_bag {a : Ty} (h : Got L T (.bag a)) : Got L T a ∧ (L.find? (.bag a)).isSome = true ∧
    (L.find? (.tuple [Ty.bool, a])).isSome = true :=
  have hh := Layout.HasWith_bag.1 h.1
  ⟨⟨hh.1, by simpa using h.2⟩, hh.2.2, hh.2.1⟩

theorem got_list {a : Ty} (h : Got L T (.list a)) : Got L T a ∧ (L.find? (.list a)).isSome = true ∧
    (L.find? (.tuple [Ty.bool, a])).isSome = true :=
  have hh := Layout.HasWith_list.1 h.1
  ⟨⟨hh.1, by simpa using h.2⟩, hh.2.2, hh.2.1⟩

theorem got_table {k w : Ty} (h : Got L T (.table k w)) : Got L T k ∧ Got L T w ∧ (L.find? (.table k w)).isSome = true ∧
    (L.find? (.tuple [Ty.bool, k, w])).isSome = true := by
  have hs := h.2
  have hh := Layout.HasWith_table.1 h.1
  simp only [Ty.sorted_table, Bool.and_eq_true] at hs
  exact ⟨⟨hh.1, hs.1⟩, ⟨hh.2.1, hs.2⟩, hh.2.2.2, hh.2.2.1⟩

theorem got_mems {ts : List Ty} (h : Layout.HasWiths L (Layout.HasDsl L T) T ts)
    (hs : ∀ t ∈ ts, t.sorted T = true) : ∀ t ∈ ts, Got L T t :=
  fun t ht => ⟨h t ht, hs t ht⟩

theorem got_tuple {ts : List Ty} (h : Got L T (.tuple ts)) : ∀ t ∈ ts, Got L T t :=
  got_mems (Layout.HasWith_tuple.1 h.1).1 (by simpa [Ty.sorteds_iff] using h.2)

theorem got_adt {n : TypeName} {a : List Ty} (h : Got L T (.adt n a)) :
    ∀ v ∈ TypeDecl.altsAt T n a, ∀ t ∈ v.tys, Got L T t := by
  obtain ⟨hh, hs⟩ := h
  have hv := (Layout.HasWith_adt.1 hh).1
  simp only [Ty.sorted_adt, List.all_eq_true] at hs
  exact fun v hv' t ht => ⟨hv v hv' t ht, hs v hv' t ht⟩

theorem defaultItems_sound (hL : SortedLayout L T) {item : List Ty} (h : ∀ a ∈ item, Got L T a) :
    GapsOk W (G.defaultItems L T item (t := t)) :=
  soundG_orGap (defaultsS_isSome hL fun a ha => ⟨(h a ha).has, (h a ha).sorted⟩)

theorem emptySlots_sound (hL : SortedLayout L T) {item : List Ty} (h : ∀ a ∈ item, Got L T a) (n : Nat) :
    GapsOk W (G.emptySlots L T item n (t := t)) :=
  soundG_bind (defaultItems_sound hL h) fun _ _ _ => soundG_ofG trivial

theorem collOf_sound (hL : SortedLayout L T) {c : Ty} {item : List Ty} (S : SlotsIn t (item.map L.sort))
    (ha : Avail L T c)
    (hf : L.Has T c → (L.find? c).isSome = true ∧ (L.find? (.tuple (Ty.bool :: item))).isSome = true)
    {hs : L.sort c = .dt (L.dtOf c)} (hi : Got L T c → ∀ a ∈ item, Got L T a) :
    GapsOk W (G.collOf L T c item S hs) :=
  soundG_look (collD_sound hL ha hf) fun _ _ hr =>
    soundG_bind (defaultItems_sound hL (hi hr.2)) fun _ _ _ => soundG_ofG trivial

theorem listOf_sound (hL : SortedLayout L T) {a : Ty} (items : TmsIn (L.sort a) t) (ha : Avail L T (.list a)) :
    GapsOk W (G.listOf L T a items) :=
  soundG_look (collD_sound hL ha has_list_coll) fun _ _ hr =>
    soundG_bind (gapsOk_foundDefault hL (got_list hr.2).1.has (got_list hr.2).1.sorted) fun _ _ _ => soundG_ofG trivial

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite}

mutual
theorem encodePat_sound (hL : SortedLayout L T) : {a : Ty} → {Δ : List Ty} → {t : TermTable} → (p : Pat T a Δ) → (s : CodeIn L a t) →
    CodeOk W L P ds H a s.val → SoundG W (fun r => CodesOk W L P ds H Δ r.2.val) (encodePat L p s)
  | _, _, _, .wild, _, _ | _, _, _, .int _, _, _ | _, _, _, .str _, _, _ | _, _, _, .bool _, _, _ => by
    rw [encodePat]; exact soundG_ofG trivial
  | _, _, _, .bind, _, h => by rw [encodePat]; exact soundG_ofG ⟨h, trivial⟩
  | _, _, _, @Pat.tuple _ ts _ ps, s, h => by
    rw [encodePat]
    exact soundG_look (foundOf_sound hL h has_tuple) fun F _ hd => soundG_build fun _ xs =>
      soundG_needs nofun fun hc => encodePats_sound hL ps _
        (codesOk_terms hc (fun a ha => avail_of_got (got_tuple hd a ha)) _)
  | _, _, _, @Pat.ctor _ i args _ v ps, s, h => by
    rw [encodePat]
    refine soundG_look (foundOf_sound hL h has_adt) fun F _ hd => soundG_build fun _ xs =>
      soundG_needs nofun fun hc => ?_
    exact soundG_bind (encodePats_sound hL ps _ (codesOk_terms hc
      (fun a ha => avail_of_got (got_adt hd _ (List.get_mem _ _) a ha)) _)) fun _ _ hr => soundG_ofG hr
  | _, _, _, .as p, s, h => by
    rw [encodePat]
    exact soundG_bind (encodePat_sound hL p s h) fun _ _ hδ => soundG_pure (codesOk_append _ _ hδ ⟨h, trivial⟩)
theorem encodePats_sound (hL : SortedLayout L T) : {ts : List Ty} → {Δ : List Ty} → {t : TermTable} → (ps : Pats T ts Δ) →
    (ss : CodesIn L ts t) → CodesOk W L P ds H ts ss.val → SoundG W (fun r => CodesOk W L P ds H Δ r.2.val)
    (encodePats L ps ss)
  | _, _, _, .nil, _, _ => by rw [encodePats]; exact soundG_ofG trivial
  | _, _, _, .cons p ps, _, h => by
    rw [encodePats]
    exact soundG_bind (encodePat_sound hL p _ h.1) fun _ _ h1 =>
      soundG_bind (encodePats_sound hL ps _ h.2) fun _ _ h2 => soundG_ofG (codesOk_append _ _ h1 h2)
end

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite} {t : TermTable}

theorem slotTerms_sound {ps : List Ty} {r : Ty} {ss : List SmtSort} (hss : ps.map L.sort = ss)
    (hps : ∀ a ∈ ps, Avail L T a)
    (hr : Avail L T r) : {t : TermTable} → (f : CodeIn L (.fn ps r) t) → CodeOk W L P ds H (.fn ps r) f.val →
    (S : List (Slot ss)) →
    (hS : SlotsValid t S) → GapsOk W (slotTerms hss f S hS)
  | _, _, _, [], _ => soundG_pure trivial
  | _, f, hf, _ :: S, _ => soundG_needs nofun fun hp =>
    soundG_bind (hf _ f.valid _ (codesOk_terms hp hps _) hr) fun h _ _ => soundG_termOf fun _ =>
      soundG_bind (slotTerms_sound hss hps hr (f.up h) hf S _) fun _ _ _ => soundG_pure trivial

theorem overSlots_sound {ps : List Ty} {r o : Ty} {ss : List SmtSort} {hss : ps.map L.sort = ss} {f : CodeIn L (.fn ps r) t}
    (hf : CodeOk W L P ds H (.fn ps r) f.val) (hps : ∀ a ∈ ps, Avail L T a) (hr : Avail L T r)
    {S : SlotsIn t ss}
    {use : {u : TermTable} → SlotsIn u ss → TmsIn (L.sort r) u → Build u (TmIn · (L.sort o))} {ho : o.termCoded = true} :
    GapsOk W (overSlots hss f S use ho) := soundG_bind (slotTerms_sound hss hps hr f hf _ _) fun _ _ _ => soundG_ofG trivial

theorem mapOver_sound (hL : SortedLayout L T) {ps : List Ty} {r : Ty} {ss : List SmtSort} {hss : ps.map L.sort = ss}
    {f : CodeIn L (.fn ps r) t} (hf : CodeOk W L P ds H (.fn ps r) f.val) (hps : ∀ a ∈ ps, Avail L T a)
    (hr : Avail L T r)
    {S : SlotsIn t ss} {c : Ty} {item : List Ty} {N : SlotItems ss → Tm (L.sort r) → SlotItems (item.map L.sort)}
    {hN : ∀ {u xs q}, xs.Valid u → q.Valid u → (N xs q).Valid u} {hs : L.sort c = .dt (L.dtOf c)} {hc : c.termCoded = true}
    (ha : Avail L T c)
    (hfind : L.Has T c → (L.find? c).isSome = true ∧ (L.find? (.tuple (Ty.bool :: item))).isSome = true)
    (hi : Got L T c → ∀ a ∈ item, Got L T a) : GapsOk W (mapOver T hss f S c item N hN hs hc) :=
  soundG_bind (slotTerms_sound hss hps hr f hf _ _) fun _ _ _ => soundG_bind (collOf_sound hL _ ha hfind hi) fun _ _ _ => soundG_ofG trivial

theorem viewOver_sound (hL : SortedLayout L T) {ss : List SmtSort} {S : SlotsIn t ss} {c : Ty} {item : List Ty}
    {N : SlotItems ss → SlotItems (item.map L.sort)} {hN : ∀ {u xs}, xs.Valid u → (N xs).Valid u} {hs : L.sort c = .dt (L.dtOf c)}
    {hc : c.termCoded = true} (ha : Avail L T c)
    (hfind : L.Has T c → (L.find? c).isSome = true ∧ (L.find? (.tuple (Ty.bool :: item))).isSome = true)
    (hi : Got L T c → ∀ a ∈ item, Got L T a) : GapsOk W (viewOver T S c item N hN hs hc) :=
  soundG_build fun _ _ => soundG_bind (collOf_sound hL _ ha hfind hi) fun _ _ _ => soundG_pure trivial

theorem onBag_sound (hL : SortedLayout L T) {F : TermTable → Type} {p : {u : TermTable} → F u → Prop} {a : Ty} {b : TmIn t (L.sort (.bag a))}
    {k : {u : TermTable} → t.Le u → Nat → SlotsIn u [L.sort a] → BuildE u F} (hb : Avail L T (.bag a))
    (hk : ∀ {u} (h : t.Le u) dt S, Got L T a → SoundG W p (k h dt S)) : SoundG W p (onBag T a b k) :=
  soundG_look (collD_sound hL hb has_bag_coll) fun _ _ hr => soundG_after fun h S => hk h _ S (got_bag hr.2).1

theorem onTable_sound (hL : SortedLayout L T) {F : TermTable → Type} {p : {u : TermTable} → F u → Prop} {k v : Ty}
    {x : TmIn t (L.sort (.table k v))} {g : {u : TermTable} → t.Le u → Nat → SlotsIn u [L.sort k, L.sort v] → BuildE u F}
    (hx : Avail L T (.table k v))
    (hk : ∀ {u} (h : t.Le u) dt S, Got L T k → Got L T v → SoundG W p (g h dt S)) :
    SoundG W p (onTable T k v x g) :=
  soundG_look (collD_sound hL hx has_table_coll) fun _ _ hr => soundG_after fun h S => hk h _ S (got_table hr.2).1 (got_table hr.2).2.1

theorem avails1 {a : Ty} (h : Got L T a) : ∀ b ∈ [a], Avail L T b := by simpa using avail_of_got h
theorem avails2 {k v : Ty} (hk : Got L T k) (hv : Got L T v) : ∀ b ∈ [k, v], Avail L T b := by
  simpa using ⟨avail_of_got hk, avail_of_got hv⟩

theorem bagOver_sound (hL : SortedLayout L T) {a r o : Ty}
    {use : Nat → {u : TermTable} → SlotsIn u [L.sort a] → TmsIn (L.sort r) u → Build u (TmIn · (L.sort o))}
    {xs : CodesIn L [.bag a, .fn [a] r] t} {ho : o.termCoded = true} (hr : Avail L T r)
    (hxs : CodesOk W L P ds H [.bag a, .fn [a] r] xs.val) : GapsOk W (bagOver T a r o use xs ho) :=
  onBag_sound hL hxs.1 fun _ _ _ ha => overSlots_sound hxs.2.1 (avails1 ha) hr

theorem tableOver_sound (hL : SortedLayout L T) {k v r o : Ty}
    {use : Nat → {u : TermTable} → SlotsIn u [L.sort k, L.sort v] → TmsIn (L.sort r) u → Build u (TmIn · (L.sort o))}
    {xs : CodesIn L [.table k v, .fn [k, v] r] t} {ho : o.termCoded = true} (hr : Avail L T r)
    (hxs : CodesOk W L P ds H [.table k v, .fn [k, v] r] xs.val) : GapsOk W (tableOver T k v r o use xs ho) :=
  onTable_sound hL hxs.1 fun _ _ _ hk hv => overSlots_sound hxs.2.1 (avails2 hk hv) hr

theorem eqFns_build_sound : {t : TermTable} → {ts : List Ty} → {f : {u : TermTable} → (a : Ty) → a ∈ ts → BuildE u (EqIn (L.sort a))} →
    (∀ {u} a h, GapsOk W (f (u := u) a h)) → GapsOk W (EqFns.build ts f (t := t))
  | _, [], _, _ => soundG_pure trivial
  | _, _ :: _, _, h => soundG_bind (h _ _) fun _ _ _ => soundG_bind (eqFns_build_sound fun a _ => h a _) fun _ _ _ => soundG_pure trivial

theorem eqFnss_build_sound : {t : TermTable} → {vs : List (Alt Ty)} →
    {f : {u : TermTable} → (a : Alt Ty) → a ∈ vs → BuildE u (In (EqFns.Valid (L := L) (ts := a.tys)))} →
    (∀ {u} a h, GapsOk W (f (u := u) a h)) → GapsOk W (EqFnss.build vs f (t := t))
  | _, [], _, _ => soundG_pure trivial
  | _, _ :: _, _, h => soundG_bind (h _ _) fun _ _ _ => soundG_bind (eqFnss_build_sound fun a _ => h a _) fun _ _ _ => soundG_pure trivial

theorem eqFn_sound (hL : SortedLayout L T) : (a : Ty) → Avail L T a → {t : TermTable} → GapsOk W
    (G.eqFn L T a (t := t))
  | .int, _, _ | .str, _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => by rw [G.eqFn]; exact soundG_pure trivial
  | .dsl _ _, ha, _ => by rw [G.eqFn]; split <;> first | exact soundG_pure trivial | exact soundG_gap nofun
  | .tuple ts, ha, _ => by
    rw [G.eqFn]; split
    · exact soundG_pure trivial
    · exact soundG_look (foundOf_sound hL ha has_tuple) fun _ _ hd =>
        soundG_bind (eqFns_build_sound fun a h => eqFn_sound hL a (avail_of_got (got_tuple hd a h))) fun _ _ _ => soundG_pure trivial
  | .adt i a, ha, _ => by
    rw [G.eqFn]; split
    · exact soundG_pure trivial
    · exact soundG_look (foundOf_sound hL ha has_adt) fun _ _ hd =>
        soundG_bind (eqFnss_build_sound fun v hv => eqFns_build_sound fun a h => eqFn_sound hL a (avail_of_got (got_adt hd v hv a h)))
          fun _ _ _ => soundG_pure trivial
  | .bag a, ha, _ => by
    rw [G.eqFn]
    exact soundG_look (collD_sound hL ha has_bag_coll) fun _ _ hr =>
      soundG_bind (eqFn_sound hL a (avail_of_got (got_bag hr.2).1)) fun _ _ _ => soundG_pure trivial
  | .table k v, ha, _ => by
    rw [G.eqFn]
    refine soundG_look (collD_sound hL ha has_table_coll) fun _ _ hr => ?_
    have hv := (got_table hr.2).2.1
    exact soundG_bind (gapsOk_foundDefault hL hv.has hv.sorted) fun _ _ _ =>
      soundG_bind (eqFn_sound hL k (avail_of_got (got_table hr.2).1)) fun _ _ _ =>
        soundG_bind (eqFn_sound hL v (avail_of_got hv)) fun _ _ _ => soundG_pure trivial
  | .list a, ha, _ => by
    rw [G.eqFn]
    refine soundG_look (collD_sound hL ha has_list_coll) fun _ _ hr => ?_
    have hv := (got_list hr.2).1
    exact soundG_bind (gapsOk_foundDefault hL hv.has hv.sorted) fun _ _ _ =>
      soundG_bind (eqFn_sound hL a (avail_of_got hv)) fun _ _ _ => soundG_pure trivial
  | .fn .., ha, _ | .param _, ha, _ => by rw [G.eqFn]; exact soundG_gap nofun
termination_by a => a.size T

theorem eqCode_sound (hL : SortedLayout L T) {a : Ty} {x y : CodeIn L a t} (hx : CodeOk W L P ds H a x.val) :
    GapsOk W (eqCode T a x y) := by
  have hf : GapsOk W (G.eqFn L T a (t := t)) := by
    by_cases h : a.termCoded = true
    · exact eqFn_sound hL _ (avail_of_term h hx)
    · cases a with
      | dsl k a => rw [G.eqFn]; split <;> first | exact soundG_pure trivial | exact soundG_gap nofun
      | fn => rw [G.eqFn]; exact soundG_gap nofun
      | _ => simp [Ty.termCoded] at h
  exact soundG_bind hf fun _ _ _ => soundG_termOf fun _ => soundG_termOf fun _ => soundG_ofG trivial

theorem encodeBin_sound (hL : SortedLayout L T) {a b c : Ty} (op : BinOp T a b c) (x : CodeIn L a t) (y : CodeIn L b t)
    (hx : CodeOk W L P ds H a x.val) (hc : Avail L T c) :
    SoundG W (fun r => CodeOk W L P ds H c r.val) (encodeBin op x y) := by
  cases op with
  | eq => exact soundG_bind (eqCode_sound hL hx) fun _ _ _ => soundG_pure hc
  | ne => exact soundG_bind (eqCode_sound hL hx) fun _ _ _ => soundG_ofG hc
  | add | sub | mul | div | mod | lt | le | gt | ge | and | or | concat => exact soundG_ofG hc

end

theorem sitesOf_mono {S S' : List (AnySite T)} (h : ∀ s ∈ S, s ∈ S') {t : Ty} {x : (Γ : List Ty) × StructureFreeSite T Γ t}
    (hx : x ∈ sitesOf S t) : x ∈ sitesOf S' t :=
  mem_sitesOf.2 (h _ (mem_sitesOf.1 hx))

structure Covers (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) : Prop where
  sorted : SortedLayout L T
  requests : ∀ e, ∀ sh ∈ externalShapesAt ds e P, Ty.sorteds T sh.key.fields = true →
    (Ty.tuple sh.key.fields).isStructureFree T = true → sh.key ∈ L.externals

def _root_.Tazuna.Ir.SendSite.CoversEntry (L : Layout) (P : List (AnySite T)) (H : List HandleSite) (w : SendSite T) : Prop :=
  (∀ n r e i j, HandleSite.ownCommand n r e i j ∈ w.handlesIn H →
    ∀ s ∈ sitesOf (w.sitesIn P) (Ty.fn [Ty.result Ty.nil j] (.list e)), Ty.sorteds T [i, .tuple s.1] = true →
      (Ty.tuple [i, .tuple s.1]).isStructureFree T = true → OwnKey.command e n i j ⟨s.2.source.1, s.1⟩ ∈ L.owns) ∧
  (∀ n r e i o, HandleSite.ownQuery n r i o ∈ w.handlesIn H →
    ∀ s ∈ sitesOf (w.sitesIn P) (Ty.fn [o] (.list e)), Ty.sorteds T [i, .tuple s.1] = true →
      (Ty.tuple [i, .tuple s.1]).isStructureFree T = true → OwnKey.query e n i o ⟨s.2.source.1, s.1⟩ ∈ L.owns)

theorem sitesIn_mono {w : SendSite T} {P P' : List (AnySite T)} (h : ∀ s ∈ P', s ∈ P) : ∀ s ∈ w.sitesIn P', s ∈ w.sitesIn P := by
  intro s hs
  unfold SendSite.sitesIn at hs ⊢
  split at hs <;> simp_all [List.mem_filter]

theorem handlesIn_mono {w : SendSite T} {H H' : List HandleSite} (h : ∀ x ∈ H', x ∈ H) :
    ∀ x ∈ w.handlesIn H', x ∈ w.handlesIn H := by
  intro x hx
  unfold SendSite.handlesIn at hx ⊢
  split at hx <;> simp_all

theorem sitesIn_sub {w : SendSite T} {P : List (AnySite T)} {s : AnySite T} (h : s ∈ w.sitesIn P) : s ∈ P := by
  unfold SendSite.sitesIn at h
  split at h
  · exact (List.mem_filter.1 h).1
  · exact h

theorem SendSite.CoversEntry.mono {L : Layout} {P P' : List (AnySite T)} {H H' : List HandleSite} {w : SendSite T}
    (hw : w.CoversEntry L P H) (hP : ∀ s ∈ P', s ∈ P) (hH : ∀ x ∈ H', x ∈ H) : w.CoversEntry L P' H' :=
  ⟨fun n r e i j hh s hs => hw.1 n r e i j (handlesIn_mono hH _ hh) s (sitesOf_mono (sitesIn_mono hP) hs),
    fun n r e i o hh s hs => hw.2 n r e i o (handlesIn_mono hH _ hh) s (sitesOf_mono (sitesIn_mono hP) hs)⟩

section
variable {L : Layout} {t : TermTable}

theorem tupleD_of_find {ts : List Ty} (h : (L.find? (.tuple ts)).isSome = true) : ∃ d, tupleD L T ts = .ok d := by
  obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 h
  exact ⟨d, by simp [tupleD, hd]⟩

theorem lacksKind_named {name : String} {fields : List Ty}
    (h : Ty.sorteds T fields = true → (Ty.tuple fields).isStructureFree T = true → False) :
    (lacksKind T name fields).Placed W := by
  unfold lacksKind
  split
  · exact nofun
  · split
    · rename_i h1 h2; exact h h2 (by simpa using h1)
    · exact nofun

theorem mem_of_findIdx {α : Type} {p : α → Bool} {xs : List α} {k : Nat} (h : xs.findIdx? p = some k) :
    ∃ x ∈ xs, p x = true := by
  have : (xs.findIdx? p).isSome = true := by simp [h]
  simpa [List.findIdx?_isSome, List.any_eq_true] using this

theorem sound_needLazy {α : Type} {r : Unit → EncodeGap} {o : Option α} (h : o = none → (r ()).Placed W) :
    Sound W (fun a => o = some a) (needLazy r o) := by rw [needLazy_eq]; exact sound_need h

theorem findIdx_lacksKind {α : Type} [BEq α] [ReflBEq α] {key : α} {xs : List α} {name : String} {fields : List Ty}
    (hk : Ty.sorteds T fields = true → (Ty.tuple fields).isStructureFree T = true → key ∈ xs) (hn : xs.findIdx? (· == key) = none) :
    (lacksKind T name fields).Placed W :=
  lacksKind_named fun h1 h2 => by
    have : (xs.findIdx? (· == key)).isSome = true := by
      simpa [List.findIdx?_isSome, List.any_eq_true] using ⟨key, hk h1 h2, BEq.rfl⟩
    simp [hn] at this

theorem externalT_sound (hL : SortedLayout L T) (key : ExternalKey) (payload : TmIn t (L.sort key.payload)) (ens response : ArgsIn t)
    (he : Avail L T (.dsl .request [key.event]))
    (hk : Ty.sorteds T key.fields = true → (Ty.tuple key.fields).isStructureFree T = true → key ∈ L.externals) : GapsOk W (externalT T key payload ens response) := by
  refine soundG_look (foundOf_sound hL he fun h => (Layout.HasWith_dsl.1 h).2) fun _ _ hd => soundG_look
    (sound_needLazy (findIdx_lacksKind fun h1 h2 => List.mem_filter.2 ⟨hk h1 h2, by simp [Ty_same_self]⟩))
    fun k _ hk' => ?_
  obtain ⟨x, hx, hxs⟩ := mem_of_findIdx hk'
  obtain rfl := eq_of_beq hxs
  have hf : Layout.HasWiths L (fun _ _ => True) T x.fields :=
    (Layout.HasWith_dsl.1 hd.1).1 _ (List.mem_append_left _ (List.mem_map_of_mem hx))
  obtain ⟨de, hde⟩ := tupleD_of_find (T := T) (Layout.HasWith_tuple.1 (hf (.tuple x.ensures.keyΓ) (by simp [ExternalKey.fields]))).2
  obtain ⟨da, hda⟩ := tupleD_of_find (T := T) (Layout.HasWith_tuple.1 (hf (.tuple x.response.Γ) (by simp [ExternalKey.fields]))).2
  exact soundG_look (P := fun _ => True) (by rw [hde]; trivial) fun _ _ _ =>
    soundG_look (P := fun _ => True) (by rw [hda]; trivial) fun _ _ _ => soundG_ofG trivial

theorem ownT_sound (hL : SortedLayout L T) (key : OwnKey) (payload : TmIn t (L.sort key.payload)) (response : ArgsIn t)
    (he : Avail L T (.dsl .request [key.event]))
    (hk : Ty.sorteds T key.fields = true → (Ty.tuple key.fields).isStructureFree T = true → key ∈ L.owns) : GapsOk W (ownT T key payload response) := by
  refine soundG_look (foundOf_sound hL he fun h => (Layout.HasWith_dsl.1 h).2) fun _ _ hd => soundG_look
    (sound_needLazy (findIdx_lacksKind fun h1 h2 => List.mem_filter.2 ⟨hk h1 h2, by simp [Ty_same_self]⟩))
    fun k _ hk' => ?_
  obtain ⟨x, hx, hxs⟩ := mem_of_findIdx hk'
  obtain rfl := eq_of_beq hxs
  have hf : Layout.HasWiths L (fun _ _ => True) T x.fields :=
    (Layout.HasWith_dsl.1 hd.1).1 _ (List.mem_append_right _ (List.mem_map_of_mem hx))
  have ha : (L.find? (.tuple x.response.Γ)).isSome = true := by
    cases x <;> exact (Layout.HasWith_tuple.1 (hf _ (by simp [OwnKey.fields, OwnKey.response]))).2
  obtain ⟨da, hda⟩ := tupleD_of_find (T := T) ha
  exact soundG_look (P := fun _ => True) (by rw [hda]; trivial) fun _ _ _ => soundG_ofG trivial

end

section
variable {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))}

theorem declared_command {n : HandleName} {i o j : Ty} (hd : Declares ds (.externalCommand n i o j)) :
    ∃ x pl, (x, DeclaredV.externalCommand n i o j pl) ∈ ds := by
  obtain ⟨⟨x, d⟩, hxd, hp⟩ := List.any_eq_true.1 hd
  simp only [HandleSite.declaredBy, HandleKey.same_iff, DeclaredV.key] at hp
  obtain ⟨hk, hn, he⟩ := hp
  cases d <;> simp [DeclaredV.kind, HandleSite.kind] at hk
  simp only [DeclaredV.handle] at hn; subst hn
  simp only [DeclaredV.types, HandleSite.types, List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  exact ⟨x, _, hxd⟩

theorem declared_query {n : HandleName} {i o : Ty} (hd : Declares ds (.externalQuery n i o)) :
    ∃ x f pl, (x, DeclaredV.externalQuery n i o f pl) ∈ ds := by
  obtain ⟨⟨x, d⟩, hxd, hp⟩ := List.any_eq_true.1 hd
  simp only [HandleSite.declaredBy, HandleKey.same_iff, DeclaredV.key] at hp
  obtain ⟨hk, hn, he⟩ := hp
  cases d <;> simp [DeclaredV.kind, HandleSite.kind] at hk
  rename_i n0 i' o' f pl
  simp only [DeclaredV.handle] at hn; subst hn
  simp only [DeclaredV.types, HandleSite.types, List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨x, f, pl, hxd⟩

theorem requestExternalCommand_shape {n : HandleName} {i o j e : Ty} {oa : ClosureCode}
    (hd : Declares ds (.externalCommand n i o j)) (ho : ClosureOk P (.fn [Ty.result o j] (.list e)) oa)
    (hStructureFree : (Ty.tuple [i, .tuple [], .tuple oa.key.Γ]).isStructureFree T = true) :
    ∃ sh ∈ externalShapesAt ds e P, sh.key = ⟨e, n, i, o, some j, .command, oa.key⟩ := by
  obtain ⟨x, _, hx⟩ := declared_command hd
  obtain ⟨⟨site, Γ⟩, env⟩ := oa
  obtain ⟨⟨aΓ, a⟩, hs, hsite, hΓ⟩ := ho
  simp only at hsite hΓ hStructureFree ⊢
  subst hsite hΓ
  refine ⟨⟨x, n, i, o, some j, .command, aΓ, a, hStructureFree⟩, ?_, rfl⟩
  simp only [externalShapesAt, List.mem_flatMap]
  refine ⟨_, hx, ?_⟩
  simp only [List.mem_filterMap]
  exact ⟨⟨aΓ, a⟩, hs, by simp [Ensures.capturedΓ, hStructureFree]⟩

theorem requestExternalQuery_shape {n : HandleName} {i o e : Ty} {ens oa : ClosureCode}
    (hd : Declares ds (.externalQuery n i o)) (hens : ClosureOk P (.fn [i, o] .bool) ens)
    (ho : ClosureOk P (.fn [o] (.list e)) oa) (hStructureFree : (Ty.tuple [i, .tuple ens.key.Γ, .tuple oa.key.Γ]).isStructureFree T = true) :
    ∃ sh ∈ externalShapesAt ds e P, sh.key = ⟨e, n, i, o, none, .query ens.key, oa.key⟩ := by
  obtain ⟨x, f, _, hx⟩ := declared_query hd
  obtain ⟨⟨site, Γ⟩, env⟩ := oa
  obtain ⟨⟨esite, Γe⟩, eenv⟩ := ens
  obtain ⟨⟨aΓ, a⟩, hs, hsite, hΓ⟩ := ho
  obtain ⟨⟨eΓ, es⟩, hes, hesite, heΓ⟩ := hens
  simp only at hsite hΓ hStructureFree hesite heΓ ⊢
  subst hsite hΓ hesite heΓ
  refine ⟨⟨x, n, i, o, none, .query ⟨eΓ, es⟩, aΓ, a, hStructureFree⟩, ?_, rfl⟩
  simp only [externalShapesAt, List.mem_flatMap]
  refine ⟨_, hx, ?_⟩
  exact List.mem_flatMap.2 ⟨⟨eΓ, es⟩, hes, List.mem_filterMap.2 ⟨⟨aΓ, a⟩, hs, by simp [Ensures.capturedΓ, hStructureFree]⟩⟩

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite} {t : TermTable}

theorem avail_bool {T : TypeTable} : Avail L T Ty.bool := fun _ => by simp only [Layout.HasWith]

theorem lookupCode_sound (hL : SortedLayout L T) {k v : Ty} (x : TmIn t (L.sort (.table k v))) (key : TmIn t (L.sort k))
    (h : Avail L T (.table k v)) : SoundG W (fun _ => Got L T (.table k v))
    (G.lookupCode L T k v x key) :=
  soundG_look (collD_sound hL h has_table_coll) fun _ _ hr => soundG_bind (eqFn_sound hL k (avail_of_got (got_table hr.2).1)) fun _ _ _ =>
    soundG_bind (gapsOk_foundDefault hL (got_table hr.2).2.1.has (got_table hr.2).2.1.sorted) fun _ _ _ => soundG_ofG hr.2

/-- The type of a result's error is there wherever the result's type is, its value's type being sorted. -/
theorem avail_error {a e : Ty} (hr : Avail L T (Ty.result a e)) (ha : a.sorted T = true) : Avail L T e :=
  fun he => (Layout.HasWith_adt.1 (hr (by simp [Ty.result, ha, he]))).1 ⟨"Error", [⟨none, e⟩]⟩ (by simp) e (by simp)

theorem pickCode_sound (hL : SortedLayout L T) {lt : {u : TermTable} → TmIn u .int → TmIn u .int → Build u (TmIn · .bool)} {a : Ty}
    {b : TmIn t (L.sort (.bag a))} {f : CodeIn L (.fn [a] .int) t} (hb : Avail L T (.bag a))
    (hf : CodeOk W L P ds H (.fn [a] .int) f.val) (hr : Avail L T (Ty.result a Ty.pickError)) :
    GapsOk W (pickCode T lt a b f) :=
  onBag_sound hL hb fun h _ S ha =>
    have hR := slotTerms_sound (ss := [L.sort a]) rfl (avails1 ha) avail_int (f.up h) hf S.val S.valid
    have hpe := avail_error hr ha.sorted
    soundG_bind hR fun _ _ _ => soundG_build fun _ _ =>
    soundG_bind (gapsOk_foundDefault hL ha.has ha.sorted) fun _ _ _ => soundG_build fun _ _ =>
    soundG_bind (variant_sound hL hr has_adt) fun _ _ _ => soundG_bind (variant_sound hL hpe has_adt) fun _ _ _ =>
    soundG_bind (variant_sound hL hr has_adt) fun _ _ _ => soundG_bind (variant_sound hL hpe has_adt) fun _ _ _ =>
    soundG_bind (variant_sound hL hr has_adt) fun _ _ _ => soundG_ofG trivial

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite} {t : TermTable}


theorem ok_length {p : Prim} {args : List Ty} (h : p.ok T args = true) : args.length = p.sig.tvars.length :=
  (Prim.ok_iff.1 h).1

def HandleOk (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite) (h : HandleSite) : Prop :=
  h ∈ H ∧ (h.kind.isExternal = true → Declares ds h)

theorem avail_bag_item {a : Ty} (h : Avail L T (.bag a)) : Avail L T a :=
  fun hs => (Layout.HasWith_bag.1 (h (by simpa using hs))).1

theorem avail_table_value {k v : Ty} (h : Avail L T (.table k v)) (hk : Got L T k) : Avail L T v :=
  fun hs => (Layout.HasWith_table.1 (h (by simp [hk.sorted, hs]))).2.1

theorem external_key (hC : Covers L P ds) {e : Ty} {key : ExternalKey} (h : ∃ sh ∈ externalShapesAt ds e P, sh.key = key)
    (hs : Ty.sorteds T key.fields = true) (hd : (Ty.tuple key.fields).isStructureFree T = true) : key ∈ L.externals := by
  obtain ⟨sh, hsh, rfl⟩ := h
  exact hC.requests _ sh hsh hs hd

/-- A request to an own command makes a key of the layout: its handle's declaration and its closure's site are covered. -/
theorem ownCommand_key {w : SendSite T} (hw : w.CoversEntry L P H) {n : HandleName} {r e i j : Ty} {oa : ClosureCode}
    (hn : HandleSite.ownCommand n r e i j ∈ w.handlesIn H) (ho : ClosureOk (w.sitesIn P) (.fn [Ty.result Ty.nil j] (.list e)) oa)
    (hs : Ty.sorteds T (OwnKey.command e n i j oa.key).fields = true)
    (hd : (Ty.tuple (OwnKey.command e n i j oa.key).fields).isStructureFree T = true) : OwnKey.command e n i j oa.key ∈ L.owns := by
  obtain ⟨s, hs', hsite, hΓ⟩ := ho
  obtain ⟨⟨site, Γ⟩, env⟩ := oa
  simp only at hsite hΓ hs hd ⊢
  subst hsite hΓ
  exact hw.1 n r _ _ _ hn s hs' hs hd

theorem ownQuery_key {w : SendSite T} (hw : w.CoversEntry L P H) {n : HandleName} {r e i o : Ty} {oa : ClosureCode}
    (hn : HandleSite.ownQuery n r i o ∈ w.handlesIn H) (ho : ClosureOk (w.sitesIn P) (.fn [o] (.list e)) oa)
    (hs : Ty.sorteds T (OwnKey.query e n i o oa.key).fields = true)
    (hd : (Ty.tuple (OwnKey.query e n i o oa.key).fields).isStructureFree T = true) : OwnKey.query e n i o oa.key ∈ L.owns := by
  obtain ⟨s, hs', hsite, hΓ⟩ := ho
  obtain ⟨⟨site, Γ⟩, env⟩ := oa
  simp only at hsite hΓ hs hd ⊢
  subst hsite hΓ
  exact hw.2 n r _ _ _ hn s hs' hs hd

theorem requestCommand_sound (hC : Covers L P ds) {w : SendSite T} {args : List Ty}
    (lit : Prim.requestCommand.Lit)
    (h : Prim.requestCommand.ok T args = true) (hw : w.CoversEntry L P H)
        {c : CodeIn L (Prim.requestCommand.ty.inst args) t} (hc : primCode L .requestCommand lit args h = .ok c)
    {u : TermTable} (hu : Fn.ok c.val u) {xs : CodesIn L [.dsl .ownCommand [argOf args 0, argOf args 1, argOf args 2, argOf args 3], argOf args 2,
      .dsl .closure [.fn [Ty.result Ty.nil (argOf args 3)] (.list (argOf args 1))]] u}
    (hn : CodeOk W L P ds (w.handlesIn H) (.dsl .ownCommand [argOf args 0, argOf args 1, argOf args 2, argOf args 3]) xs.val.1)
    (ho : ClosureOk (w.sitesIn P) (.fn [Ty.result Ty.nil (argOf args 3)] (.list (argOf args 1))) xs.val.2.2.1)
    (hr : Avail L T (Prim.requestCommand.sig.ret.inst args)) :
    SoundG W (fun o => CodeOk W L P ds H (Prim.requestCommand.sig.ret.inst args) o.1.val) (Fn.run c.val hu xs) := by
  cases hc
  exact soundG_mono (soundG_termOf (F := CondIn L _) fun _ => soundG_bind (ownT_sound hC.sorted _ _ _ hr (ownCommand_key hw hn ho)) fun _ _ _ => soundG_ofG (p := fun _ => True) trivial) fun o _ => codeOk_term rfl hr o.1.val

theorem requestQuery_sound (hC : Covers L P ds) {w : SendSite T} {args : List Ty} (lit : Prim.requestQuery.Lit)
    (h : Prim.requestQuery.ok T args = true) (hw : w.CoversEntry L P H)
        {c : CodeIn L (Prim.requestQuery.ty.inst args) t} (hc : primCode L .requestQuery lit args h = .ok c)
    {u : TermTable} (hu : Fn.ok c.val u) {xs : CodesIn L [.dsl .ownQuery [argOf args 0, argOf args 2, argOf args 3], argOf args 2,
      .dsl .closure [.fn [argOf args 3] (.list (argOf args 1))]] u}
    (hn : CodeOk W L P ds (w.handlesIn H) (.dsl .ownQuery [argOf args 0, argOf args 2, argOf args 3]) xs.val.1)
    (ho : ClosureOk (w.sitesIn P) (.fn [argOf args 3] (.list (argOf args 1))) xs.val.2.2.1)
    (hr : Avail L T (Prim.requestQuery.sig.ret.inst args)) :
    SoundG W (fun o => CodeOk W L P ds H (Prim.requestQuery.sig.ret.inst args) o.1.val) (Fn.run c.val hu xs) := by
  cases hc
  exact soundG_mono (soundG_termOf (F := CondIn L _) fun _ => soundG_bind (ownT_sound hC.sorted _ _ _ hr (ownQuery_key hw hn ho)) fun _ _ _ => soundG_ofG (p := fun _ => True) trivial) fun o _ => codeOk_term rfl hr o.1.val

theorem primCode_sound (hC : Covers L P ds) (p : Prim) (lit : p.Lit) (args : List Ty) (h : p.ok T args = true)
    (hp : ∀ x ∈ handleOf p args lit, HandleOk ds H x) (hany : p.sends = true → (⟨none, none⟩ : SendSite T).CoversEntry L P H) :
    Sound W (fun c => CodeOk W L P ds H (p.ty.inst args) c.val) (primCode L p lit args h (t := t)) := by
  have hL := hC.sorted
  match p, args, h with
  | .length, _, _ | .dateFromEpochDay, _, _ | .dateAddDays, _, _ | .dateDaysBetween, _, _
  | .durationMilliseconds, _, _ | .durationSeconds, _, _ | .durationMinutes, _, _ | .durationHours, _, _
  | .durationAdd, _, _ | .instantAdd, _, _ | .instantDiff, _, _ | .instantIsBefore, _, _ | .instantIsAfter, _, _
  | .rule, _, _ => exact codeOk_closed fun _ _ _ => soundG_ofG trivial
  | .require, args, _ =>
    exact codeOk_closed fun _ hx hr => soundG_bind (hx.2.2.1 _ _ .nil trivial hr) fun _ _ _ => soundG_termOf fun _ =>
      soundG_bind (variant_sound hL hr has_adt) fun _ _ _ => soundG_ofG trivial
  | .bagSize, args, _ => exact codeOk_closed fun _ hx _ => onBag_sound hL hx.1 fun _ _ _ _ => soundG_ofG trivial
  | .bagFilter, args, _ | .bagCount, args, _ | .bagAny, args, _ | .bagAll, args, _ =>
    exact codeOk_closed fun _ hx _ => bagOver_sound hL avail_bool hx
  | .bagSum, args, _ => exact codeOk_closed fun _ hx _ => bagOver_sound hL avail_int hx
  | .bagMap, args, _ =>
    exact codeOk_closed fun _ hx hr => onBag_sound hL hx.1 fun _ _ _ ha => mapOver_sound hL hx.2.1 (avails1 ha) (avail_bag_item hr)
      (hN := by exact fun _ hq => ⟨hq, trivial⟩) hr has_bag_coll fun h => by simpa using (got_bag h).1
  | .bagInsert, args, _ =>
    exact codeOk_closed fun _ hx _ => soundG_termOf fun _ => soundG_build fun _ _ =>
      onBag_sound hL hx.1 fun _ _ _ _ => soundG_ofG trivial
  | .bagContains, args, _ =>
    exact codeOk_closed fun _ hx _ => soundG_bind (eqFn_sound hL _ (avail_bag_item hx.1)) fun _ _ _ => soundG_termOf fun _ =>
      onBag_sound hL hx.1 fun _ _ _ _ => soundG_ofG trivial
  | .bagMinBy, args, _ | .bagMaxBy, args, _ => exact codeOk_closed fun _ hx hr => pickCode_sound hL hx.1 hx.2.1 hr
  | .tableNew, args, _ =>
    exact codeOk_closed fun _ _ hr => soundG_look (collD_sound hL hr has_table_coll) fun _ _ hc =>
      soundG_bind (emptySlots_sound hL (by simpa using ⟨(got_table hc.2).1, (got_table hc.2).2.1⟩) _) fun _ _ _ => soundG_ofG trivial
  | .tableSize, args, _ => exact codeOk_closed fun _ hx _ => onTable_sound hL hx.1 fun _ _ _ _ _ => soundG_ofG trivial
  | .tableFilter, args, _ | .tableCount, args, _ | .tableAny, args, _ | .tableAll, args, _ =>
    exact codeOk_closed fun _ hx _ => tableOver_sound hL avail_bool hx
  | .tableMap, args, _ =>
    exact codeOk_closed fun _ hx hr => onTable_sound hL hx.1 fun _ _ _ hk hv => mapOver_sound hL hx.2.1 (avails2 hk hv)
      (avail_table_value hr hk) (hN := by exact fun hx hq => ⟨hx.1, hq, trivial⟩) hr has_table_coll
      fun h => by simpa using ⟨(got_table h).1, (got_table h).2.1⟩
  | .tableKeys, args, _ =>
    exact codeOk_closed fun _ hx hr => onTable_sound hL hx.1 fun _ _ _ _ _ => viewOver_sound hL (hN := by exact fun hx => ⟨hx.1, trivial⟩) hr
      has_bag_coll fun h => by simpa using (got_bag h).1
  | .tableValues, args, _ =>
    exact codeOk_closed fun _ hx hr => onTable_sound hL hx.1 fun _ _ _ _ _ => viewOver_sound hL (hN := by exact fun hx => ⟨hx.2.1, trivial⟩) hr
      has_bag_coll fun h => by simpa using (got_bag h).1
  | .tableRemove, args, _ =>
    exact codeOk_closed fun _ hx _ => soundG_look (collD_sound hL hx.1 has_table_coll) fun _ _ hc =>
      soundG_bind (eqFn_sound hL _ (avail_of_got (got_table hc.2).1)) fun _ _ _ => soundG_termOf fun _ =>
        onTable_sound hL hx.1 fun _ _ _ _ _ => soundG_ofG trivial
  | .tableInsert, args, _ =>
    exact codeOk_closed fun _ hx _ => soundG_look (collD_sound hL hx.1 has_table_coll) fun _ _ hc =>
      soundG_bind (eqFn_sound hL _ (avail_of_got (got_table hc.2).1)) fun _ _ _ => soundG_termOf fun _ =>
        soundG_termOf fun _ => onTable_sound hL hx.1 fun _ _ _ _ _ => soundG_ofG trivial
  | .bagFromList, args, _ =>
    exact codeOk_closed fun _ hx hr => soundG_look (collD_sound hL hx.1 has_list_coll) fun _ _ _ => soundG_build fun _ _ =>
      soundG_bind (collOf_sound hL _ hr has_bag_coll fun h => by simpa using (got_bag h).1) fun _ _ _ => soundG_pure trivial
  | .tableFromList, args, _ =>
    exact codeOk_closed fun _ hx hr => soundG_look (collD_sound hL hr has_table_coll) fun _ _ hc =>
      soundG_look (collD_sound hL hx.1 has_list_coll) fun _ _ hl =>
      soundG_bind (eqFn_sound hL _ (avail_of_got (got_table hc.2).1)) fun _ _ _ =>
      soundG_look (tupleD_sound hL (avail_of_got (got_list hl.2).1)) fun _ _ _ =>
      soundG_bind (emptySlots_sound hL (by simpa using ⟨(got_table hc.2).1, (got_table hc.2).2.1⟩) _) fun _ _ _ => soundG_ofG trivial
  | .tableGet, args, _ =>
    exact codeOk_closed fun _ hx hr => soundG_termOf fun _ => soundG_bind (lookupCode_sound hL _ _ hx.1) fun _ _ hc =>
      soundG_bind (variant_sound hL hr has_adt) fun _ _ _ =>
      soundG_bind (variant_sound hL (avail_error hr (got_table hc).2.1.sorted) has_adt) fun _ _ _ =>
      soundG_bind (variant_sound hL hr has_adt) fun _ _ _ => soundG_ofG trivial
  | .tableLookup, args, _ =>
    exact codeOk_closed fun _ hx hr => soundG_termOf fun _ => soundG_bind (lookupCode_sound hL _ _ hx.1) fun _ _ hc =>
      soundG_needs nofun fun hv =>
      soundG_bind (hx.2.2.2.1 _ _ (.cons (.ofTerm hv _) .nil) ⟨codeOk_term hv (avail_of_got (got_table hc).2.1) _, trivial⟩ hr) fun _ _ _ =>
      soundG_termOf fun _ => soundG_bind (variant_sound hL hr has_adt) fun _ _ _ => soundG_ofG trivial
  | .fresh, _, _ | .outsideId, _, _ =>
    exact codeOk_closed fun _ _ hr => soundG_bind (variant_sound hL hr Layout.HasWith_id.1) fun _ _ _ => soundG_ofG trivial
  | .externalCommand, args, h => match args, ok_length h with
    | [_, _, _], _ => exact fun _ _ _ _ _ => soundG_ofG ((hp _ rfl).2 rfl)
  | .externalQuery, args, h => match args, ok_length h with
    | [_, _], _ => exact fun _ _ _ hx _ => soundG_ofG ⟨(hp _ rfl).2 rfl, hx.1⟩
  | .command, args, h => match args, ok_length h with
    | [_, _, _, _, _], _ => exact fun _ _ _ _ _ => soundG_ofG (hp _ rfl).1
  | .query, args, h => match args, ok_length h with
    | [_, _, _, _], _ => exact fun _ _ _ _ _ => soundG_ofG (hp _ rfl).1
  | .ownCommand, args, h => match args, ok_length h with
    | [_, _, _, _], _ => exact fun _ _ _ _ _ => soundG_ofG (hp _ rfl).1
  | .ownQuery, args, h => match args, ok_length h with
    | [_, _, _], _ => exact fun _ _ _ _ _ => soundG_ofG (hp _ rfl).1
  | .requestExternalCommand, args, _ =>
    exact codeOk_closed fun xs hx hr => soundG_termOf fun _ => soundG_bind (externalT_sound hL _ _ _ _ hr fun hs hd =>
      external_key hC (requestExternalCommand_shape hx.1 hx.2.2.1 hd) hs hd) fun _ _ _ => soundG_ofG trivial
  | .requestExternalQuery, args, _ =>
    exact codeOk_closed fun xs hx hr => soundG_termOf fun _ => soundG_bind (externalT_sound hL _ _ _ _ hr fun hs hd =>
      external_key hC (requestExternalQuery_shape hx.1.1 hx.1.2 hx.2.2.1 hd) hs hd) fun _ _ _ => soundG_ofG trivial
  | .requestCommand, args, h =>
    exact fun _ hu xs hx hr => requestCommand_sound hC lit h (hany rfl) rfl hu hx.1 hx.2.2.1 hr
  | .requestQuery, args, h =>
    exact fun _ hu xs hx hr => requestQuery_sound hC lit h (hany rfl) rfl hu hx.1 hx.2.2.1 hr
  | .spec, _, _ | .service, _, _ | .anyService, _, _ | .machine, _, _ | .timers, _, _
  | .noTimers, _, _ | .lateByAtMost, _, _ | .unbounded, _, _ | .reaction, _, _
  | .external, _, _ | .topic, _, _ | .declareCommand, _, _ | .declareQuery, _, _
  | .declareOwnCommand, _, _ | .declareOwnQuery, _, _ | .declareTopic, _, _ | .declareExternalCommand, _, _
  | .declareExternalQuery, _, _ | .subscribe, _, _ | .model, _, _ | .scope, _, _ | .bounds, _, _
  | .values, _, _ | .valuesFor, _, _ | .explore, _, _ | .search, _, _ | .commandInput, _, _
  | .queryInput, _, _ | .topicInput, _, _ | .externalCommandInput, _, _ | .externalQueryInput, _, _
  | .budgets, _, _ | .bound, _, _ | .instancesBound, _, _ | .deadline, _, _ => exact reportable_one nofun
  | .outside, _, _ => exact fun _ _ _ _ _ => soundG_ofG trivial

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite} {t : TermTable}

/-- A call: `R` is what the called code asks of the arguments' codes. -/
theorem call_sound {k n : Nat} {hk : k ≤ n} {Γ ps : List Ty} {r : Ty} (gs : GlobalsIn L T n t) (σ : CodesIn L Γ t)
    (f : Expr T k Γ (.fn ps r))
    (args : Exprs T k Γ ps) {R : (codeds L ps).Code → Prop}
    (hf : SoundG W (fun o => ∀ u (hu : o.1.val.ok u) (xs : CodesIn L ps u), R xs.val →
      SoundG W (fun q => CodeOk W L P ds H r q.1.val) (o.1.val.run hu xs)) (encode hk f gs σ))
    (hargs : ∀ {u} (h : t.Le u), SoundG W (fun o => R o.1.val) (encodes hk args (gs.lift h) (σ.lift h))) :
    SoundG W (fun o => CodeOk W L P ds H r o.1.val) (encode hk (.call f args) gs σ) := by
  rw [encode]
  exact soundG_both hf hargs fun _ a h2 b ha hb => soundG_bind (ha _ (a.1.up h2).valid b.1 hb) fun _ _ hr => soundG_ofG hr

theorem prim_placed {k n : Nat} {hk : k ≤ n} {Γ : List Ty} (gs : GlobalsIn L T n t) (σ : CodesIn L Γ t) {p : Prim} {args : List Ty}
    {hp : p.ok T args = true} {pl : PrimAt p} (hpl : W pl.ref) {c : CodeIn L (p.ty.inst args) t}
    (hc : primCode L p pl.lit args hp = .ok c) :
    SoundG W (fun o => o.1.val = (CodeIn.placed pl.ref _ c).val) (encode hk (.prim p args hp pl) gs σ) := by
  rw [encode]
  exact soundG_placed hpl (soundG_look (P := (· = c)) (by rw [hc]; rfl) fun _ _ h => by subst h; exact soundG_ofG rfl)

theorem handleCall_sound {k n : Nat} {hk : k ≤ n} {Γ ps : List Ty} {r : Ty} (gs : GlobalsIn L T n t)
    (σ : CodesIn L Γ t) (f : Expr T k Γ (.fn ps r))
    (args : Exprs T k Γ ps) (hf : f.Placed W) {h : HandleSite} (hh : handleAt f args = some h)
    (hok : HandleOk ds H h)
    (hargs : ∀ {u} (h : t.Le u), SoundG W (fun o => CodesOk W L P ds H ps o.1.val) (encodes hk args (gs.lift h) (σ.lift h))) :
    SoundG W (fun o => CodeOk W L P ds H r o.1.val) (encode hk (.call f args) gs σ) := by
  unfold handleAt at hh
  split at hh
  · rename_i p ts hp pl args
    cases p <;> try (simp [handleOf] at hh; done)
    case externalCommand =>
      obtain ⟨a, b, c, rfl⟩ : ∃ a b c, ts = [a, b, c] := by
        match ts, ok_length hp with | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
      simp only [handleOf, Option.some.injEq] at hh
      subst hh
      refine call_sound gs σ _ args (soundG_mono (prim_placed gs σ hf rfl) fun o ho => ?_) hargs
      obtain ⟨⟨f, hv⟩, c⟩ := o; cases ho
      exact fun u hu xs _ => soundG_placed hf (soundG_ofG (hok.2 rfl))
    case externalQuery =>
      obtain ⟨a, b, rfl⟩ : ∃ a b, ts = [a, b] := by
        match ts, ok_length hp with | [a, b], _ => exact ⟨a, b, rfl⟩
      simp only [handleOf, Option.some.injEq] at hh
      subst hh
      refine call_sound gs σ _ args (soundG_mono (prim_placed gs σ hf rfl) fun o ho => ?_) hargs
      obtain ⟨⟨f, hv⟩, c⟩ := o; cases ho
      exact fun u hu xs hxs => soundG_placed hf (soundG_ofG ⟨hok.2 rfl, hxs.1⟩)
    case command =>
      obtain ⟨a, b, c, d, k, rfl⟩ : ∃ a b c d k, ts = [a, b, c, d, k] := by
        match ts, ok_length hp with | [a, b, c, d, k], _ => exact ⟨a, b, c, d, k, rfl⟩
      simp only [handleOf, Option.some.injEq] at hh
      subst hh
      refine call_sound gs σ _ args (soundG_mono (prim_placed gs σ hf rfl) fun o ho => ?_) hargs
      obtain ⟨⟨f, hv⟩, c⟩ := o; cases ho
      exact fun u hu xs _ => soundG_placed hf (soundG_ofG hok.1)
    case query =>
      obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, ts = [a, b, c, d] := by
        match ts, ok_length hp with | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
      simp only [handleOf, Option.some.injEq] at hh
      subst hh
      refine call_sound gs σ _ args (soundG_mono (prim_placed gs σ hf rfl) fun o ho => ?_) hargs
      obtain ⟨⟨f, hv⟩, c⟩ := o; cases ho
      exact fun u hu xs _ => soundG_placed hf (soundG_ofG hok.1)
    case ownCommand =>
      obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, ts = [a, b, c, d] := by
        match ts, ok_length hp with | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
      simp only [handleOf, Option.some.injEq] at hh
      subst hh
      refine call_sound gs σ _ args (soundG_mono (prim_placed gs σ hf rfl) fun o ho => ?_) hargs
      obtain ⟨⟨f, hv⟩, c⟩ := o; cases ho
      exact fun u hu xs _ => soundG_placed hf (soundG_ofG hok.1)
    case ownQuery =>
      obtain ⟨a, b, c, rfl⟩ : ∃ a b c, ts = [a, b, c] := by
        match ts, ok_length hp with | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
      simp only [handleOf, Option.some.injEq] at hh
      subst hh
      refine call_sound gs σ _ args (soundG_mono (prim_placed gs σ hf rfl) fun o ho => ?_) hargs
      obtain ⟨⟨f, hv⟩, c⟩ := o; cases ho
      exact fun u hu xs _ => soundG_placed hf (soundG_ofG hok.1)
  · simp at hh

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite} {t : TermTable}

theorem ExprAt.tys_head {k : Nat} {Γ : List Ty} {t : Ty} (e : Expr T k Γ t) : t ∈ ExprAt.tys e := by
  cases e <;> simp [ExprAt.tys]

abbrev globalsV {T : Signatures} {k : Nat} : Visit T k ((t : Ty) × T.GlobalBelow k t) where
  own {_ t} e := match e with
    | .global g => [⟨t, g⟩]
    | _ => []

abbrev sitesV {T : Signatures} {k : Nat} : Visit T k ((Γ : List Ty) × (t : Ty) × T.SiteBelow k Γ t) where
  own e := match e with
    | .close s _ _ | .closeRequest s _ _ _ => [⟨_, _, s⟩]
    | _ => []

theorem ExprAt.globals_eq_collect {T : Signatures} {k : Nat} {Γ : List Ty} {t : Ty} (e : Expr T k Γ t) :
    e.globals = e.collect globalsV := by
  revert Γ t e
  apply ExprAt.rec (motive_1 := fun _ _ e => e.globals = e.collect globalsV)
    (motive_2 := fun _ _ es => es.globals = es.collect globalsV) (motive_3 := fun _ _ es => es.globals = es.collect globalsV)
    (motive_4 := fun _ _ p => p.globals = p.collect globalsV) (motive_5 := fun _ _ _ _ _ cs => cs.globals = cs.collect globalsV)
  all_goals walk_eq ExprAt.globals ExprsAt.globals ItemsAt.globals PatchAt.globals ClausesAt.globals

theorem ExprsAt.globals_eq_collect {T : Signatures} {k : Nat} {Γ : List Ty} : {ts : List Ty} → (es : Exprs T k Γ ts) →
    es.globals = es.collect globalsV
  | _, .nil => rfl
  | _, .cons e es => by rw [ExprsAt.globals, ExprsAt.collect_cons, ExprAt.globals_eq_collect, ExprsAt.globals_eq_collect es]

theorem ExprAt.sites_eq_collect {T : Signatures} {k : Nat} {Γ : List Ty} {t : Ty} (e : Expr T k Γ t) : e.sites = e.collect sitesV := by
  revert Γ t e
  apply ExprAt.rec (motive_1 := fun _ _ e => e.sites = e.collect sitesV)
    (motive_2 := fun _ _ es => es.sites = es.collect sitesV) (motive_3 := fun _ _ es => es.sites = es.collect sitesV)
    (motive_4 := fun _ _ p => p.sites = p.collect sitesV) (motive_5 := fun _ _ _ _ _ cs => cs.sites = cs.collect sitesV)
  all_goals walk_eq ExprAt.sites ExprsAt.sites ItemsAt.sites PatchAt.sites ClausesAt.sites

/-- The layout covers what a definition and every one it reaches use. -/
structure CoversEntry (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite)
    {n : Nat} {s : Signature} (h : T.At n s) : Prop where
  tys : ∀ u ∈ h.entry (T.code.uses tysC), Avail L T u
  sites : ∀ x ∈ h.entry (T.code.uses sitesC), x ∈ P
  handles : ∀ x ∈ h.entry (T.code.uses handlesC), HandleOk ds H x
  sends : ∀ w ∈ h.entry (T.code.uses (sendsC (T.code.uses handlesC))), w.CoversEntry L P H

theorem CoversEntry.narrow {n : Nat} {s : Signature} {h : T.At n s} (hc : CoversEntry L P ds H h) :
    CoversEntry L P ds (h.entry (T.code.uses handlesC)) h :=
  ⟨hc.tys, hc.sites, fun x hx => ⟨hx, (hc.handles x hx).2⟩,
    fun w hw => SendSite.CoversEntry.mono (hc.sends w hw) (fun _ h => h) fun x hx => (hc.handles x hx).1⟩

/-- A table's code of each global the layout covers has only reportable gaps. -/
def CodesSound (W : NodeRef → Prop) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T)))
    {n : Nat} (gs : GlobalCodes L T.toSignatures n) : Prop :=
  ∀ (m : Nat) (a : Ty) (g : T.GlobalBelow m a) (hn : g.2.place < n) (H : List HandleSite), CoversEntry L P ds H g.2 →
    Sound W (fun r => CodeOk W L P ds H a r.1) (gs.entry g.2 hn)

theorem sound_globalCode {n m : Nat} {a : Ty} {p : (coded L a).Code → Prop} (g : T.GlobalBelow m a) (hn : g.2.place < n)
    (gs : GlobalsIn L T.toSignatures n t) (h : Sound W (fun r => p r.1) (gs.val.entry g.2 hn)) :
    Sound W (fun r => p r.1.val) (globalCode g hn gs) := by
  unfold globalCode
  split <;> rename_i e <;> rw [e] at h <;> exact h

variable {k n : Nat} {hk : k ≤ n} {gs : GlobalsIn L T.toSignatures n t}

theorem sendAt_prim {Γ ps : List Ty} {r : Ty} {f : Expr T k Γ (.fn ps r)} {args : Exprs T k Γ ps} {w : SendSite T}
    (h : sendAt (T.code.uses handlesC) f args = some w) : sendPrim f = true ∧
      w = ⟨(args.globalCallAt? 0).map fun x => x.2.2.entry (T.code.uses handlesC), args.closeSiteAt? 2⟩ := by
  unfold sendAt at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

theorem globalCall_code {Γ : List Ty} {a : Ty} (σ : CodesIn L Γ t) (n : Expr T k Γ a) {i : (t : Ty) × T.GlobalBelow k t}
    (hi : n.globalCall? = some i) (hgs : CodesSound W L P ds gs.val)
    (hg : ∀ y ∈ n.globals, CoversEntry L P ds H y.2.2) (ha : Avail L T a) :
    SoundG W (fun o => CodeOk W L P ds (i.2.2.entry (T.code.uses handlesC)) a o.1.val) (encode hk n gs σ) := by
  unfold ExprAt.globalCall? at hi
  split at hi
  · rename_i v
    cases hi
    refine call_sound gs σ _ _ (R := fun _ => True) ?_ fun _ => by rw [encodes]; exact soundG_ofG trivial
    rw [encode]
    have hf : SoundG W (fun o => CodeOk W L P ds (v.2.entry (T.code.uses handlesC)) _ o.1.val)
        (Build.pure (globalCode v (Nat.lt_of_lt_of_le v.2.place_lt hk) gs)) :=
      sound_globalCode (p := CodeOk W L P ds (v.2.entry (T.code.uses handlesC)) _) v _ gs
        (hgs _ _ v _ _ (hg ⟨_, v⟩ (by simp [ExprAt.globals])).narrow)
    exact soundG_mono hf fun _ hf u hu xs _ => hf u hu xs trivial ha
  · cases hi

theorem closeSite_code {Γ : List Ty} {u : Ty} (σ : CodesIn L Γ t) (oa : Expr T k Γ (.dsl .closure [u])) {s : AnySite T}
    (hs : oa.closeSite? = some s) : KeepsOk (encode hk oa gs σ) fun _ o => (show ClosureCode from o.1.val).key.site = s.source.1 := by
  unfold ExprAt.closeSite? at hs
  split at hs
  · rename_i heq1 heq2
    cases hs
    simp only [Ty.dsl.injEq, List.cons.injEq, and_true, true_and] at heq1
    subst heq1
    cases heq2
    rw [encode]
    exact placed_keeps (.bind .trivial fun _ _ _ => .needs fun _ => fun _ _ _ h => by cases h; rfl)
  · cases hs

theorem sitesOf_filter {P : List (AnySite T)} {a : Ty} {x : (Γ : List Ty) × StructureFreeSite T Γ a} (hx : x ∈ sitesOf P a)
    (s : SiteName) (he : x.2.source.1 = s) : x ∈ sitesOf (P.filter (·.source.1 == s)) a :=
  mem_sitesOf.2 (List.mem_filter.2 ⟨mem_sitesOf.1 hx, by simpa using he⟩)

theorem encodes_cons_keeps {Γ ts : List Ty} {a : Ty} {e : Expr T k Γ a} {es : Exprs T k Γ ts} {gs : GlobalsIn L T n t} {σ : CodesIn L Γ t}
    {p : (coded L a).Code → Prop} {q : (codeds L ts).Code → Prop} (he : KeepsOk (encode hk e gs σ) fun _ o => p o.1.val)
    (hes : ∀ {u} (h : t.Le u), KeepsOk (encodes hk es (gs.lift h) (σ.lift h)) fun _ o => q o.1.val) :
    KeepsOk (encodes hk (.cons e es) gs σ) fun _ o => p o.1.val.1 ∧ q o.1.val.2 := by
  rw [encodes]
  exact bothE_keeps he hes fun _ _ _ _ ha hb _ _ _ h => by cases h; exact ⟨ha _ (.refl _), hb _ (.refl _)⟩

/-- What the codes of a send's arguments say of where they are written: they fit, the name's code names handles that its
global's code names, and the closure's code is the written closure's. -/
def SendArgs (W : NodeRef → Prop) (L : Layout) (P : List (AnySite T)) (ds : List (String × ExternalDeclaredV T))
    (H : List HandleSite) {k : Nat}
    {Γ : List Ty} {a b c : Ty} (n : Expr T k Γ a) (oa : Expr T k Γ (.dsl .closure [c]))
        (x : (codeds L [a, b, .dsl .closure [c]]).Code) : Prop :=
  CodesOk W L P ds H _ x ∧ (∀ k, n.globalCall? = some k → CodeOk W L P ds (k.2.2.entry (T.code.uses handlesC)) a x.1) ∧
    ∀ s, oa.closeSite? = some s → (show ClosureCode from x.2.2.1).key.site = s.source.1

theorem sendArgs_code {Γ : List Ty} {a b c : Ty} (σ : CodesIn L Γ t) (n : Expr T k Γ a) (i : Expr T k Γ b)
    (oa : Expr T k Γ (.dsl .closure [c])) (hgs : CodesSound W L P ds gs.val)
    (hg : ∀ y ∈ n.globals, CoversEntry L P ds H y.2.2) (hn : Avail L T a)
    (h : SoundG W (fun o => CodesOk W L P ds H _ o.1.val) (encodes hk (.cons n (.cons i (.cons oa .nil))) gs σ)) :
    SoundG W (fun o => SendArgs W L P ds H (b := b) n oa o.1.val) (encodes hk (.cons n (.cons i (.cons oa .nil))) gs σ) :=
  soundG_and h (encodes_cons_keeps (p := fun x => ∀ k, n.globalCall? = some k → CodeOk W L P ds (k.2.2.entry (T.code.uses handlesC)) a x)
    (q := fun x : (codeds L [b, .dsl .closure [c]]).Code => ∀ s, oa.closeSite? = some s →
        (show ClosureCode from x.2.1).key.site = s.source.1)
    (fun X hX o ho _ hq => (globalCall_code σ n hq hgs hg hn).keeps X hX o ho) fun _ =>
    (encodes_cons_keeps (p := fun _ => True)
      (q := fun x : (codeds L [.dsl .closure [c]]).Code => ∀ s, oa.closeSite? = some s → (show ClosureCode from x.1).key.site = s.source.1)
      .trivial fun _ => (encodes_cons_keeps (q := fun _ => True)
        (p := fun x : (coded L (.dsl .closure [c])).Code => ∀ s, oa.closeSite? = some s → (show ClosureCode from x).key.site = s.source.1)
        (fun X hX o ho _ hs => closeSite_code _ oa hs X hX o ho) fun _ => .trivial).mono fun _ _ _ h => h.1).mono fun _ _ _ h => h.2)

/-- The site a send's closure is of is among those the send can name. -/
theorem closureOk_sitesIn {a : Ty} {c : ClosureCode} (ho : ClosureOk P a c) {hs : Option (List HandleSite)} {site : Option (AnySite T)}
    (h : ∀ s, site = some s → c.key.site = s.source.1) : ClosureOk (SendSite.sitesIn ⟨hs, site⟩ P) a c := by
  obtain ⟨s, hs', hsite, hΓ⟩ := ho
  refine ⟨s, ?_, hsite, hΓ⟩
  cases site with
  | none => simpa [SendSite.sitesIn] using hs'
  | some sid => simp only [SendSite.sitesIn]; exact sitesOf_filter hs' sid.source.1 (hsite.trans (h sid rfl))

theorem sendCall_sound (hC : Covers L P ds) {Γ ps : List Ty} {r : Ty} (σ : CodesIn L Γ t)
    (f : Expr T k Γ (.fn ps r))
    (args : Exprs T k Γ ps) (hf : f.Placed W) {w : SendSite T} (hsa : sendAt (T.code.uses handlesC) f args = some w)
    (hw : w.CoversEntry L P H)
    (hgs : CodesSound W L P ds gs.val) (hg : ∀ y ∈ args.globals, CoversEntry L P ds H y.2.2) (htys : ∀ u ∈ ExprsAt.tys args, Avail L T u)
    (hargs : ∀ {u} (h : t.Le u), SoundG W (fun o => CodesOk W L P ds H ps o.1.val) (encodes hk args (gs.lift h) (σ.lift h)))
    (hr : Avail L T r) : SoundG W (fun o => CodeOk W L P ds H r o.1.val) (encode hk (.call f args) gs σ) := by
  have hL := hC.sorted
  obtain ⟨hsp, rfl⟩ := sendAt_prim hsa
  unfold sendPrim at hsp
  split at hsp
  · rename_i p ts hp pl
    cases p <;> simp only [Prim.sends, Bool.false_eq_true] at hsp
    case requestCommand =>
      rcases args with _ | ⟨n, _ | ⟨i, _ | ⟨oa, _ | ⟨_, _⟩⟩⟩⟩
      simp only [ExprsAt.globalCallAt?, ExprsAt.closeSiteAt?] at hw
      refine call_sound (R := SendArgs W L P ds H n oa) gs σ _ _ (soundG_mono (prim_placed gs σ hf rfl) fun o ho => ?_) fun h =>
        sendArgs_code _ n i oa hgs (fun w hw => hg w (List.mem_append_left _ hw))
            (htys _ (List.mem_append_left _ (ExprAt.tys_head n))) (hargs h)
      obtain ⟨⟨f, hv⟩, c⟩ := o; cases ho
      rintro u hu xs ⟨hx, hqn, hqo⟩
      refine soundG_placed hf (requestCommand_sound hC pl.lit hp hw rfl _ ?_
        (closureOk_sitesIn hx.2.2.1 hqo) hr)
      cases hgc : n.globalCall? with
      | none => simp only [SendSite.handlesIn, Option.map_none]; exact hx.1
      | some k => simp only [SendSite.handlesIn, Option.map_some]; exact hqn k hgc
    case requestQuery =>
      rcases args with _ | ⟨n, _ | ⟨i, _ | ⟨oa, _ | ⟨_, _⟩⟩⟩⟩
      simp only [ExprsAt.globalCallAt?, ExprsAt.closeSiteAt?] at hw
      refine call_sound (R := SendArgs W L P ds H n oa) gs σ _ _ (soundG_mono (prim_placed gs σ hf rfl) fun o ho => ?_) fun h =>
        sendArgs_code _ n i oa hgs (fun w hw => hg w (List.mem_append_left _ hw))
            (htys _ (List.mem_append_left _ (ExprAt.tys_head n))) (hargs h)
      obtain ⟨⟨f, hv⟩, c⟩ := o; cases ho
      rintro u hu xs ⟨hx, hqn, hqo⟩
      refine soundG_placed hf (requestQuery_sound hC pl.lit hp hw rfl _ ?_
        (closureOk_sitesIn hx.2.2.1 hqo) hr)
      cases hgc : n.globalCall? with
      | none => simp only [SendSite.handlesIn, Option.map_none]; exact hx.1
      | some k => simp only [SendSite.handlesIn, Option.map_some]; exact hqn k hgc
  · cases hsp

/-- The layout covers what an expression writes, and each global it names. -/
structure NodesOk (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite)
    {k : Nat} (c : {α : Type} → Visit T k α → List α) : Prop where
  tys : ∀ u ∈ c tysV, Avail L T u
  sites : ∀ s ∈ c sitesV, (⟨s.1, s.2.1, s.2.2.any⟩ : AnySite T) ∈ P
  handles : ∀ h ∈ c handlesV, HandleOk ds H h
  sends : ∀ x ∈ c (sendsV (T.code.uses handlesC)), x.CoversEntry L P H
  globals : ∀ g ∈ c globalsV, CoversEntry L P ds H g.2.2

theorem NodesOk.mono {c c' : {α : Type} → Visit T k α → List α} (h : NodesOk L P ds H c)
    (hs : ∀ {α : Type} (v : Visit T k α), ∀ x ∈ c' v, x ∈ c v) : NodesOk L P ds H c' :=
  ⟨fun u hu => h.tys u (hs _ u hu), fun x hx => h.sites x (hs _ x hx), fun x hx => h.handles x (hs _ x hx),
    fun x hx => h.sends x (hs _ x hx), fun w hw => h.globals w (hs _ _ hw)⟩

theorem NodesOk.own {Γ : List Ty} {t : Ty} {e : Expr T k Γ t} (h : NodesOk L P ds H (ExprAt.collect · e)) : Avail L T t :=
  h.tys t (ExprAt.tys_eq_collect e ▸ ExprAt.tys_head e)

mutual
theorem encode_sound (hD : T.code.Placed W) (hC : Covers L P ds) : {Γ : List Ty} → {a : Ty} → {t : TermTable} → (e : Expr T k Γ a) →
    (gs : GlobalsIn L T.toSignatures n t) → CodesSound W L P ds gs.val →
    (σ : CodesIn L Γ t) → CodesOk W L P ds H Γ σ.val → NodesOk L P ds H (ExprAt.collect · e) → e.Placed W →
    SoundG W (fun o => CodeOk W L P ds H a o.1.val) (encode hk e gs σ)
  | _, _, _, .int _, _, _, _, _, _, _ => by rw [encode]; exact soundG_ofG avail_int
  | _, _, _, .str s, _, _, _, _, _, _ => by rw [encode]; exact soundG_ofG avail_str
  | _, _, _, .bool _, _, _, _, _, _, _ => by rw [encode]; exact soundG_ofG avail_bool
  | _, _, _, .var v, _, _, σ, hσ, _, _ => by rw [encode]; exact soundG_ofG (codeOk_var v σ hσ)
  | _, a, _, .global v, gs, hgs, _, _, hU, _ => by
    rw [encode]
    exact sound_globalCode (p := CodeOk W L P ds H a) v _ gs (hgs _ _ v _ H (hU.globals ⟨_, v⟩ (by simp)))
  | _, _, _, .ctor v es _, gs, hgs, σ, hσ, hU, h0 => by
    rw [encode]
    exact soundG_placed h0.1 (soundG_bind (encodes_sound hD hC es gs hgs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2) fun _ _ _ =>
      soundG_needs nofun fun _ =>
        soundG_bind (variant_sound hC.sorted hU.own has_adt) fun _ _ _ => soundG_pure (codeOk_term rfl hU.own _))
  | _, _, _, .field _ _ _ e _, gs, hgs, σ, hσ, hU, h0 => by
    rw [encode]
    exact soundG_placed h0.1 (soundG_bind (encode_sound hD hC e gs hgs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2) fun _ _ hx =>
      soundG_look (foundOf_sound hC.sorted hx has_adt) fun _ _ _ => soundG_build fun _ _ =>
        soundG_needs nofun fun hc => soundG_pure (codeOk_term hc hU.own _))
  | _, _, _, .index e k _, gs, hgs, σ, hσ, hU, h0 => by
    rw [encode]
    exact soundG_placed h0.1 (soundG_bind (encode_sound hD hC e gs hgs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2) fun _ _ hx =>
      soundG_look (foundOf_sound hC.sorted hx has_tuple) fun _ _ _ => soundG_build fun _ _ =>
        soundG_needs nofun fun hc => soundG_pure (codeOk_term hc hU.own _))
  | _, _, _, .update _ e p _, gs, hgs, σ, hσ, hU, h0 => by
    rw [encode]
    exact soundG_placed h0.1 (soundG_bind (encode_sound hD hC e gs hgs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2.1) fun h x hx =>
      soundG_look (foundOf_sound hC.sorted hx has_adt) fun F _ _ =>
        have hp := encodePatch_sound hD hC p (gs.lift h) hgs (σ.lift h) hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2.2
          F.d (F.viewT (x.1.term rfl) rfl) 0
        soundG_bind hp fun _ _ _ => soundG_ofG (codeOk_term rfl hU.own _))
  | _, r, t, .call f args, gs, hgs, σ, hσ, hU, h0 => by
    have hargs := fun {u} (h : t.Le u) => encodes_sound hD hC args (gs.lift h) hgs (σ.lift h) hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2
    cases hha : handleAt f args with
    | some h => exact handleCall_sound gs σ f args h0.1 hha (hU.handles h (by simp [hha])) hargs
    | none =>
      cases hsa : sendAt (T.code.uses handlesC) f args with
      | some w =>
        exact sendCall_sound hC σ f args h0.1 hsa (hU.sends w (by simp [hsa])) hgs
          (fun w hw => hU.globals w (by simp [← ExprsAt.globals_eq_collect, hw]))
          (fun u hu => hU.tys u (by simp [← ExprsAt.tys_eq_collect, hu])) hargs
          (hU.tys r (by simp))
      | none =>
        exact call_sound gs σ f args (soundG_mono (encode_sound hD hC f gs hgs σ hσ ⟨fun u hu => hU.tys u (by simp [hu]),
          fun s h => hU.sites s (by simp [h]), fun h hm => hU.handles h (by simp [hha, hm]),
          fun x hx => hU.sends x (by simp [sendPrim_of_sendAt hsa, hx]), fun w hw => hU.globals w (by simp [hw])⟩ h0.1)
          fun _ hf u hu xs hxs => hf u hu xs hxs (hU.tys r (by simp))) hargs
  | _, _, _, .lam body, gs, hgs, σ, hσ, hU, h0 => by
    rw [encode]
    exact soundG_ofG fun _ hu xs hxs _ => encode_sound hD hC body (gs.lift hu) hgs _ (codesOk_append xs (σ.lift hu) hxs hσ)
      (hU.mono fun _ _ hx => by simp [hx]) h0
  | _, _, _, .let_ e body, gs, hgs, σ, hσ, hU, h0 => by
    rw [encode]
    exact soundG_bind (encode_sound hD hC e gs hgs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0.1) fun h x hx =>
      have hb := encode_sound hD hC body (gs.lift h) hgs (.cons x.1 (σ.lift h)) ⟨hx, hσ⟩ (hU.mono fun _ _ hx => by simp [hx]) h0.2
      soundG_bind hb fun _ _ hr => soundG_ofG hr
  | _, _, _, .case e cs _ _, gs, hgs, σ, hσ, hU, h0 => by
    rw [encode]
    exact soundG_placed h0.1 (soundG_bind (encode_sound hD hC e gs hgs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2.1) fun h _ hx =>
      have hcs := encodeClauses_sound hD hC cs (gs.lift h) hgs (σ.lift h) hσ _ hx (hU.mono fun _ _ hx => by simp [hx]) h0.2.2
      soundG_bind hcs fun _ _ hr => soundG_ofG (hr _ (Option.some_get _).symm))
  | _, _, _, .list items _, gs, hgs, σ, hσ, hU, h0 => by
    rw [encode]
    exact soundG_placed h0.1 (soundG_bind (encodeItems_sound hD hC items gs hgs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2) fun _ _ _ =>
      soundG_needs nofun fun _ =>
        soundG_bind (listOf_sound hC.sorted _ hU.own) fun _ _ _ =>
        soundG_ofG (codeOk_term rfl hU.own _))
  | _, _, _, .tuple es _, gs, hgs, σ, hσ, hU, h0 => by
    rw [encode]
    exact soundG_placed h0.1 (soundG_bind (encodes_sound hD hC es gs hgs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2) fun _ _ _ =>
      soundG_needs nofun fun _ => soundG_bind (variant_sound hC.sorted hU.own has_tuple) fun _ _ _ =>
        soundG_pure (codeOk_term rfl hU.own _))
  | _, _, _, .bin op l r _, gs, hgs, σ, hσ, hU, h0 => by
    rw [encode]
    have hl : NodesOk L P ds H (ExprAt.collect · l) := hU.mono fun _ _ hx => by simp [hx]
    exact soundG_placed h0.1 (soundG_both (encode_sound hD hC l gs hgs σ hσ hl h0.2.1)
      (fun h => encode_sound hD hC r (gs.lift h) hgs (σ.lift h) hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2.2) fun _ x h2 _ hx _ =>
      soundG_bind (encodeBin_sound hC.sorted op (x.1.up h2) _ hx hU.own) fun _ _ hr => soundG_ofG hr)
  | _, _, _, .not e, gs, hgs, σ, hσ, hU, h0 => by
    rw [encode]
    exact soundG_bind (encode_sound hD hC e gs hgs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0) fun _ _ _ => soundG_ofG avail_bool
  | _, _, _, .neg e, gs, hgs, σ, hσ, hU, h0 => by
    rw [encode]
    exact soundG_bind (encode_sound hD hC e gs hgs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0) fun _ _ _ => soundG_ofG avail_int
  | _, _, _, .prim p args hp pl, _, _, _, _, hU, hp' => by
    rw [encode]
    exact soundG_placed hp' (soundG_look (primCode_sound hC p pl.lit args hp (fun x hx => hU.handles x (by simp_all))
      (fun hp' => hU.sends _ (by simp [hp']))) fun _ _ hc => soundG_ofG (codeOk_placed hp' hc))
  | _, _, _, .close site env ht, gs, hgs, σ, hσ, hU, h0 => by
    rw [encode]
    exact soundG_placed (hD.2 site.any).1 (soundG_bind (encodes_sound hD hC env gs hgs σ hσ
        (hU.mono fun _ _ hx => by simp [hx]) h0) fun _ _ _ =>
      soundG_needs nofun fun _ => soundG_pure ⟨⟨_, ⟨site.any, ht⟩⟩, mem_sitesOf.2 (hU.sites ⟨_, _, site⟩ (by simp)), rfl, rfl⟩)
  | _, _, _, .closeRequest site .., _, _, _, _, _, _ => by
    rw [encode]; exact soundG_gap fun _ h => Option.some.inj h ▸ (hD.2 site.any).1
theorem encodes_sound (hD : T.code.Placed W) (hC : Covers L P ds) : {Γ : List Ty} → {ts : List Ty} → {t : TermTable} →
    (es : Exprs T k Γ ts) →
    (gs : GlobalsIn L T.toSignatures n t) → CodesSound W L P ds gs.val → (σ : CodesIn L Γ t) →
        CodesOk W L P ds H Γ σ.val → NodesOk L P ds H (ExprsAt.collect · es) → es.Placed W →
    SoundG W (fun o => CodesOk W L P ds H ts o.1.val) (encodes hk es gs σ)
  | _, _, _, .nil, _, _, _, _, _, _ => by rw [encodes]; exact soundG_ofG trivial
  | _, _, _, .cons e es, gs, hgs, σ, hσ, hU, h0 => by
    rw [encodes]
    exact soundG_both (encode_sound hD hC e gs hgs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0.1)
      (fun h => encodes_sound hD hC es (gs.lift h) hgs (σ.lift h) hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2)
      fun _ _ _ _ h h' => soundG_ofG ⟨h, h'⟩
theorem encodeItems_sound (hD : T.code.Placed W) (hC : Covers L P ds) : {Γ : List Ty} → {a : Ty} → {t : TermTable} →
    (es : Items T k Γ a) →
    (gs : GlobalsIn L T.toSignatures n t) → CodesSound W L P ds gs.val → (σ : CodesIn L Γ t) →
        CodesOk W L P ds H Γ σ.val → NodesOk L P ds H (ItemsAt.collect · es) → es.Placed W →
    GapsOk W (encodeItems hk es gs σ)
  | _, _, _, .nil, _, _, _, _, _, _ => by rw [encodeItems]; exact soundG_ofG trivial
  | _, _, _, .cons e es, gs, hgs, σ, hσ, hU, h0 => by
    rw [encodeItems]
    exact soundG_both (encode_sound hD hC e gs hgs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0.1)
      (fun h => encodeItems_sound hD hC es (gs.lift h) hgs (σ.lift h) hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2)
      fun _ _ _ _ _ _ => soundG_ofG trivial
theorem encodePatch_sound (hD : T.code.Placed W) (hC : Covers L P ds) : {Γ : List Ty} → {ts : List Ty} → {t : TermTable} →
    (p : Patch T k Γ ts) →
    (gs : GlobalsIn L T.toSignatures n t) → CodesSound W L P ds gs.val → (σ : CodesIn L Γ t) →
        CodesOk W L P ds H Γ σ.val → NodesOk L P ds H (PatchAt.collect · p) → p.Placed W →
    (d : Nat) → (x : TmIn t (.dt d)) → (j : Nat) → GapsOk W (encodePatch hk p gs σ d x j)
  | _, _, _, .nil, _, _, _, _, _, _, _, _, _ => by rw [encodePatch]; exact soundG_ofG trivial
  | _, _, _, .keep rest, gs, hgs, σ, hσ, hU, h0, d, x, j => by
    rw [encodePatch]
    exact soundG_bind (encodePatch_sound hD hC rest gs hgs σ hσ
        (hU.mono fun _ _ hx => by simp [hx]) h0 d x _) fun _ _ _ => soundG_ofG trivial
  | _, _, _, .set e rest, gs, hgs, σ, hσ, hU, h0, d, x, j => by
    rw [encodePatch]
    have he : NodesOk L P ds H (ExprAt.collect · e) := hU.mono fun _ _ hx => by simp [hx]
    exact soundG_both (p := fun _ => True) (q := fun _ => True)
      (soundG_bind (encode_sound hD hC e gs hgs σ hσ he h0.1) fun _ _ _ => soundG_termOf fun _ => soundG_pure trivial)
      (fun h => encodePatch_sound hD hC rest (gs.lift h) hgs (σ.lift h) hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2 d (x.lift h) _)
      fun _ _ _ _ _ _ => soundG_ofG trivial
theorem encodeClauses_sound (hD : T.code.Placed W) (hC : Covers L P ds) : {Γ : List Ty} → {a r : Ty} → {sh : List Shape} →
    {ne : Bool} → {t : TermTable} →
    (cs : Clauses T k Γ a r sh ne) → (gs : GlobalsIn L T.toSignatures n t) → CodesSound W L P ds gs.val →
        (σ : CodesIn L Γ t) → CodesOk W L P ds H Γ σ.val →
    (s : CodeIn L a t) →
    CodeOk W L P ds H a s.val → NodesOk L P ds H (ClausesAt.collect · cs) → cs.Placed W →
    SoundG W (fun o => ∀ p, o.val = some p → CodeOk W L P ds H r p.1.val) (encodeClauses hk cs gs σ s)
  | _, _, _, _, _, _, .nil, _, _, _, _, _, _, _, _ => by rw [encodeClauses]; exact soundG_pure fun _ h => nomatch h
  | _, _, r, _, _, _, .cons p body rest, gs, hgs, σ, hσ, s, hs, hU, h0 => by
    rw [encodeClauses]
    have hbd : NodesOk L P ds H (ExprAt.collect · body) := hU.mono fun _ _ hx => by simp [hx]
    refine soundG_both (p := fun x => CodeOk W L P ds H r x.2.1.val) (soundG_bind (encodePat_sound hC.sorted p s hs) fun h m hδ =>
        soundG_bind (encode_sound hD hC body (gs.lift h) hgs _ (codesOk_append _ (σ.lift h) hδ hσ) hbd h0.1) fun _ _ hb => soundG_pure hb)
      (fun h => encodeClauses_sound hD hC rest (gs.lift h) hgs (σ.lift h) hσ (s.up h) hs (hU.mono fun _ _ hx => by simp [hx]) h0.2)
      fun _ (m, b) _ o hb _ => ?_
    match o with
    | ⟨none, _⟩ => exact soundG_pure fun p hp => by cases hp; exact hb
    | ⟨some o, _⟩ => exact soundG_needs nofun fun hr => soundG_ofG fun p _ => codeOk_term hr hbd.own _
  | _, _, r, _, _, _, .guarded p g body rest, gs, hgs, σ, hσ, s, hs, hU, h0 => by
    rw [encodeClauses]
    have hbd : NodesOk L P ds H (ExprAt.collect · body) := hU.mono fun _ _ hx => by simp [hx]
    refine soundG_both (p := fun x => CodeOk W L P ds H r x.2.2.1.val) (soundG_bind (encodePat_sound hC.sorted p s hs) fun h m hδ =>
        have hσ' := codesOk_append _ (σ.lift h) hδ hσ
        soundG_both (encode_sound hD hC g (gs.lift h) hgs _ hσ' (hU.mono fun _ _ hx => by simp [hx]) h0.1)
          (fun h' => encode_sound hD hC body (gs.lift (h.trans h')) hgs
              ((m.2.append (σ.lift h)).lift h') hσ' hbd h0.2.1) fun _ _ _ _ _ hb => soundG_pure hb)
      (fun h => encodeClauses_sound hD hC rest (gs.lift h) hgs (σ.lift h) hσ (s.up h) hs (hU.mono fun _ _ hx => by simp [hx]) h0.2.2)
      fun _ (m, g, b) _ o hb _ => ?_
    match o with
    | ⟨none, _⟩ => exact soundG_ofG fun p hp => by cases hp; exact hb
    | ⟨some o, _⟩ => exact soundG_needs nofun fun hr => soundG_ofG fun p _ => codeOk_term hr hbd.own _
end

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite}

/-- What the layout covers of a definition, it covers of the definition's own nodes and of each global it names. -/
theorem CoversEntry.nodes {n : Nat} {s : Signature} {h : T.At n s} (hc : CoversEntry L P ds H h) :
    NodesOk L P ds H (ExprAt.collect · (T.code.define h.place s h.getElem?_place).body) := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  simp only [T.code.uses_entry (h := h), ExprAt.usesWith, tysC, sitesC, handlesC, sendsC, List.mem_append, List.mem_flatMap,
    List.mem_map, ExprAt.tys_eq_collect, ExprAt.handles_eq_collect, ExprAt.sends_eq_collect, ExprAt.globals_eq_collect,
    ExprAt.sites_eq_collect] at h1 h2 h3 h4
  exact ⟨fun u hu => h1 u (.inl (.inl hu)), fun x hx => h2 _ (.inl (.inl ⟨x, hx, rfl⟩)), fun x hx => h3 x (.inl (.inl hx)),
    fun x hx => h4 x (.inl (.inl hx)), fun g hg => ⟨fun u hu => h1 u (.inl (.inr ⟨g, hg, hu⟩)),
      fun x hx => h2 x (.inl (.inr ⟨g, hg, hx⟩)), fun x hx => h3 x (.inl (.inr ⟨g, hg, hx⟩)), fun x hx => h4 x (.inl (.inr ⟨g, hg, hx⟩))⟩⟩

/-- The gaps of a definition's code are reportable where the layout covers its body. -/
def EntrySound (W : NodeRef → Prop) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T)))
    {k : Nat} : (s : Signature) → s.Def T.toSignatures k → (entryCoded L s).Code → Prop
  | .global _ a, e, c => ∀ H, NodesOk L P ds H (ExprAt.collect · e) → e.Placed W → Sound W (fun r => CodeOk W L P ds H a r.1) c
  | .site .., _, _ => True

variable (hD : T.code.Placed W) (hC : Covers L P ds)
include hD hC

theorem entryCode_sound {k : Nat} {t : TermTable} (gs : { gs : GlobalsIn L T.toSignatures k t // ∀ M, GlobalsOk (T := T) M gs })
    (hgs : CodesSound W L P ds gs.1.val) : (s : Signature) → (d : s.Def T.toSignatures k) →
    EntrySound W L P ds s d (entryCode gs s d).val.1
  | .global _ a, e => by
    intro H hU h0
    have h := encode_sound (hk := Nat.le_refl k) hD hC (H := H) e gs.1 hgs .nil trivial hU h0
    unfold SoundG at h
    show Sound W _ (Except.map _ _)
    cases e' : (encode (Nat.le_refl k) e gs.1 .nil).val <;> rw [e'] at h <;> exact h
  | .site .., _ => by exact trivial

/-- The program's codes of its globals have only reportable gaps where the layout covers them. -/
theorem globalCodes_sound : (n : Nat) → (h : n ≤ T.size) → {t : TermTable} →
    CodesSound W L P ds (T.globalCodes L n h (t := t)).val.1.val
  | 0, _, _ => fun _ _ _ hn => nomatch hn
  | n + 1, h, t => by
    intro m a g hn H hc
    have ih := globalCodes_sound n (Nat.le_of_succ_le h) (t := t)
    have hs : T.signatures[n]? = some T.signatures[n] := Array.getElem?_eq_getElem h
    have hent := entryCode_sound hD hC (T.globalCodes L n (Nat.le_of_succ_le h) (t := t)).val ih _ (T.code.define n _ hs)
    show Sound W _ ((GlobalCodes.push (T.globalCodes L n (Nat.le_of_succ_le h) (t := t)).val.1.val _ hs
      (entryCode (T.globalCodes L n (Nat.le_of_succ_le h) (t := t)).val _ (T.code.define n _ hs)).val.1).entry g.2 hn)
    revert hent
    generalize (entryCode (T.globalCodes L n (Nat.le_of_succ_le h) (t := t)).val _ (T.code.define n _ hs)).val.1 = c
    generalize (T.globalCodes L n (Nat.le_of_succ_le h) (t := t)).val.1.val = gs at ih ⊢
    generalize T.signatures[n] = s at hs c ⊢
    intro hent
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn' | hp
    · rw [GlobalCodes.entry_of (gs.push s hs c) g.2 hn ((Vector.getElem_push_lt hn').trans (gs.entry_spec g.2 hn'))]
      exact ih m a g hn' H hc
    · subst hp
      obtain rfl : s = .global g.1 _ := Option.some.inj (hs.symm.trans g.2.getElem?_place)
      rw [GlobalCodes.entry_of (gs.push _ hs c) g.2 hn Vector.getElem_push_eq]
      exact hent H hc.nodes (hD.1 g.any)

theorem siteCode_sound {Γ : List Ty} {a : Ty} {t : TermTable} (gs : GlobalTable L T t) (s : T.Site Γ a)
    (σ : CodesIn L Γ t) (hσ : CodesOk W L P ds H Γ σ.val)
    (hc : CoversEntry L P ds H s.2) : SoundG W (fun o => CodeOk W L P ds H a o.1.val) (siteCode gs s σ) := by
  have hgs : CodesSound W L P ds gs.codes.val := by
    obtain ⟨val, t0, hle, rfl⟩ := gs
    exact globalCodes_sound hD hC _ _
  exact encode_sound hD hC (T.code.site s).body gs.codes hgs σ hσ hc.nodes (hD.2 s).2

end

end Tazuna.Smt
