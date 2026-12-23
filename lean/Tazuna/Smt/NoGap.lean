import Tazuna.Smt.CheckedState
import Tazuna.Ir.TyWithin

namespace Tazuna.Smt

variable {T : Ir.TypeTable} {W : Ir.NodeRef → Prop}

open Tazuna.Ir BuildE


def _root_.Tazuna.Smt.Unencodable.within (n : Nat) : Unencodable → Bool
  | .function t | .equality t | .unsortable t | .slots t => t.within n
  | .builtin _ | .requestClosure => true

/-- What a line of check can name: the types below `types`, and the constructs `written` holds of. -/
structure Nameable where
  types : Nat
  written : NodeRef → Prop

abbrev _root_.Tazuna.Ir.CheckedSpec.nameable (_ : CheckedSpec T W) : Nameable := ⟨T.layoutSize, W⟩

/-- The gap is of a construct with no terms (no layout gap), and a line can name its types and its construct. -/
def EncodeGap.Named (nm : Nameable) : EncodeGap → Prop
  | .unencodable l pl => l.within nm.types = true ∧ ∀ ref ∈ pl, nm.written ref
  | .layout _ => False

variable {tb : Nat} {nm : Nameable}

def EncodeGaps.Reportable (nm : Nameable) (g : EncodeGaps) : Prop := ∀ r ∈ g.toList, r.Named nm

theorem reportable_one {r : EncodeGap} (h : r.Named nm) : (r : EncodeGaps).Reportable nm := by
  intro r' hr; simp only [EncodeGaps.toList, List.mem_singleton] at hr; subst hr; exact h

/-- The encoding has terms where `p` holds of them, or each gap it meets is reportable. -/
def Sound (nm : Nameable) {α : Type} (p : α → Prop) : Except EncodeGaps α → Prop
  | .ok a => p a
  | .error r => r.Reportable nm

section
variable {α β : Type} {p : α → Prop} {q : β → Prop}

/-- A definition's error is its gaps. -/
theorem errorsOf_single {x : Except EncodeGaps α} (h : Sound nm p x) :
    ∀ r ∈ errorsOf (single x), r.Reportable nm := by
  intro r hr
  cases x with
  | ok _ => cases hr
  | error r' => simp only [single, Except.mapError, errorsOf, List.mem_singleton] at hr; subst hr; exact h

theorem reportable_append {a b : EncodeGaps} (ha : a.Reportable nm) (hb : b.Reportable nm) :
    EncodeGaps.Reportable nm ⟨a.first, a.rest ++ b.toList⟩ := by
  intro r hr
  have hr' : r = a.first ∨ r ∈ a.rest ∨ r ∈ b.toList := by
    simpa only [EncodeGaps.toList, List.mem_cons, List.mem_append] using hr
  rcases hr' with rfl | hr | hr
  · exact ha _ (List.mem_cons_self ..)
  · exact ha _ (List.mem_cons_of_mem _ hr)
  · exact hb _ hr

theorem sound_mono {x : Except EncodeGaps α} {p' : α → Prop} (hx : Sound nm p x) (h : ∀ a, p a → p' a) :
    Sound nm p' x := by
  cases x with
  | error r => exact hx
  | ok a => exact h a hx

theorem sound_placed {x : Except EncodeGaps α} {pl : NodeRef} (hpl : nm.written pl) (hx : Sound nm p x) :
    Sound nm p (x.mapError (EncodeGaps.at pl)) := by
  cases x with
  | ok a => exact hx
  | error g =>
    intro r hr
    simp only [EncodeGaps.at, EncodeGaps.toList, List.mem_cons, List.mem_map] at hr
    have key : ∀ r', r' ∈ g.toList → (r'.at pl).Named nm := fun r' hr' => by
      have h := hx r' hr'
      cases r' with
      | unencodable l o =>
        cases o with
        | none => exact ⟨h.1, fun _ hr => Option.some.inj hr ▸ hpl⟩
        | some _ => exact h
      | layout _ => exact h
    rcases hr with rfl | ⟨r', hr', rfl⟩
    · exact key _ (List.mem_cons_self ..)
    · exact key _ (List.mem_cons_of_mem _ hr')

theorem sound_need {r : EncodeGap} {o : Option α} (h : o = none → r.Named nm) :
    Sound nm (fun a => o = some a) (need r o) := by
  cases o with
  | none => exact reportable_one (h rfl)
  | some a => rfl

end

section
variable {t : TermTable} {F G H : TermTable → Type} {p : {u : TermTable} → F u → Prop} {q : {u : TermTable} → G u → Prop}

/-- A build has a value where `p` holds of it, or each gap it meets is reportable. -/
def SoundG (nm : Nameable) (p : {u : TermTable} → F u → Prop) (x : BuildE t F) : Prop := Sound nm p x.val

/-- Each gap a build meets is reportable. -/
abbrev GapsOk (nm : Nameable) (x : BuildE t F) : Prop := SoundG nm (fun _ => True) x

theorem soundG_bind {x : BuildE t F} {k : {u : TermTable} → t.Le u → F u → BuildE u G} (hx : SoundG nm p x)
    (hk : ∀ {u} (h : t.Le u) (a : F u), p a → SoundG nm q (k h a)) : SoundG nm q (bindE x k) := by
  rcases x with ⟨u, h, e | a⟩
  · exact hx
  · exact hk h a hx

theorem soundG_after {x : Build t F} {k : {u : TermTable} → t.Le u → F u → BuildE u G}
    (hk : ∀ {u} (h : t.Le u) (a : F u), SoundG nm q (k h a)) : SoundG nm q (x.bind k) := hk x.le x.val

theorem soundG_build {x : Build t F} {k : {u : TermTable} → t.Le u → F u → BuildE u G}
    (hk : ∀ {u} (h : t.Le u) (a : F u), SoundG nm q (k h a)) : SoundG nm q (bindE (ofG x) k) := hk x.le x.val

theorem soundG_ofG {x : Build t F} (h : p x.val) : SoundG nm p (ofG x) := h

theorem soundG_pure {a : F t} (h : p a) : SoundG nm p (.pure (.ok a) : BuildE t F) := h

theorem soundG_gap {r : EncodeGap} (h : r.Named nm) : SoundG nm p (.pure (.error r) : BuildE t F) :=
  reportable_one h

theorem soundG_mono {x : BuildE t F} {p' : {u : TermTable} → F u → Prop} (hx : SoundG nm p x)
    (h : ∀ {u} (a : F u), p a → p' a) :
    SoundG nm p' x := sound_mono hx h

theorem soundG_look {α : Type} {P : α → Prop} {x : Except EncodeGaps α} {k : (a : α) → x = .ok a → BuildE t G}
    (hx : Sound nm P x)
    (hk : ∀ a h, P a → SoundG nm q (k a h)) : SoundG nm q (look x k) := by
  cases x with
  | ok a => exact hk a rfl hx
  | error e => exact hx

theorem soundG_needs {P : Prop} [Decidable P] {r : EncodeGap} {k : P → BuildE t F} (hr : r.Named nm)
    (hk : ∀ h, SoundG nm p (k h)) : SoundG nm p (needs P r k) := by
  unfold needs; split
  · exact hk _
  · exact soundG_gap hr

theorem soundG_termOf {L : Layout} {a : Ty} {c : CodeIn L a t} {k : TmIn t (L.sort a) → BuildE t F}
    (ha : a.within nm.types = true)
    (hk : ∀ x, SoundG nm p (k x)) : SoundG nm p (termOf c k) := soundG_needs ⟨ha, nofun⟩ fun _ => hk _

theorem soundG_orGap {r : EncodeGap} {o : Option (Make F)} (h : o.isSome) : GapsOk nm (orGap r o : BuildE t F) := by
  cases o with
  | none => cases h
  | some b => exact trivial

theorem soundG_orGap_of {r : EncodeGap} {o : Option (Make F)} (h : o = none → r.Named nm) :
    GapsOk nm (orGap r o : BuildE t F) := by
  cases o with
  | none => exact soundG_gap (h rfl)
  | some b => exact trivial

theorem gapsOk_sure {α : Type} {P : TermTable → α → Prop} {x : BuildE t fun _ => α} {p : α → Prop} {h : KeepsOk x P}
    (hx : SoundG (F := fun _ => α) nm (fun a => p a) x) :
    GapsOk nm (sure x h) := by
  rcases x with ⟨u, hu, e | a⟩
  · exact hx
  · exact trivial

theorem soundG_placed {x : BuildE t F} {pl : NodeRef} (hpl : nm.written pl) (hx : SoundG nm p x) :
    SoundG nm p (placed pl x) :=
  sound_placed hpl hx

theorem soundG_both {x : BuildE t F} {y : {u : TermTable} → t.Le u → BuildE u G}
    {k : {u v : TermTable} → t.Le u → F u → u.Le v → G v → BuildE v H} {s : {u : TermTable} → H u → Prop}
    (hx : SoundG nm p x)
    (hy : ∀ {u} (h : t.Le u), SoundG nm q (y h))
    (hk : ∀ {u v} (h : t.Le u) (a : F u) (h' : u.Le v) (b : G v), p a → q b → SoundG nm s (k h a h' b)) :
    SoundG nm s (bothE x y k) := by
  rcases x with ⟨u, h, r⟩
  suffices ∀ z : BuildE u G, SoundG nm q z → SoundG nm s (z.bind fun h' b => match r, b with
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
theorem soundG_and {x : BuildE t F} {p' : {u : TermTable} → F u → Prop} (hx : SoundG nm p x)
    (h : KeepsOk x fun _ a => p' a) :
    SoundG nm (fun a => p a ∧ p' a) x := by
  rcases x with ⟨u, hu, e | a⟩
  · exact hx
  · exact ⟨hx, h u (.refl _) a rfl⟩

theorem SoundG.keeps {x : BuildE t F} (hx : SoundG nm p x) : KeepsOk x fun _ a => p a := by
  rcases x with ⟨u, hu, e | a⟩
  · exact fun _ _ _ h => nomatch h
  · exact fun _ _ _ h => by cases h; exact hx

end

section
variable {t : TermTable} {α β : Type} {P : TermTable → α → Prop} {Q : TermTable → β → Prop} {F G : TermTable → Type}

theorem mem_errorsOf_map {f : α → β} {x : Except (List EncodeGaps) α} {r : EncodeGaps} (h : r ∈ errorsOf (f <$> x)) : r ∈ errorsOf x := by
  rwa [errorsOf_map] at h

/-- Every gap a report collects is one check reports. -/
def AllReported (nm : Nameable) (x : Report t F) : Prop := ∀ r ∈ errorsOf x.val, r.Reportable nm

theorem allReported_pure {e : Except (List EncodeGaps) (F t)} (h : ∀ r ∈ errorsOf e, r.Reportable nm) :
    AllReported nm (.pure e) := h

theorem allReported_one {p : {u : TermTable} → F u → Prop} {x : BuildE t F} (hx : SoundG nm p x) :
    AllReported nm (.one x) :=
  errorsOf_single hx

theorem errorsOf_defined {p : α → Prop} {x : Except EncodeGaps α} (hx : Sound nm p x) :
    ∀ r ∈ errorsOf (Defined.of x), r.Reportable nm := by
  cases x with
  | ok a => exact fun _ h => nomatch h
  | error e => exact errorsOf_single (x := .error e) (p := p) hx

theorem allReported_check {x : Except (List EncodeGaps) α} (h : ∀ r ∈ errorsOf x, r.Reportable nm) :
    AllReported nm (Report.check (t := t) x) := by
  cases x <;> exact h

theorem allReported_andThen {x : Report t F} {k : {u : TermTable} → t.Le u → F u → Report u G} (hx : AllReported nm x)
    (hk : ∀ {u} (h : t.Le u) a, AllReported nm (k h a)) : AllReported nm (x.andThen k) := by
  rcases x with ⟨u, h, e | a⟩
  · exact hx
  · exact hk h a

theorem allReported_look {p : α → Prop} {x : Except EncodeGaps α} {k : α → Report t F} (hx : Sound nm p x)
    (hk : ∀ a, p a → AllReported nm (k a)) : AllReported nm (.look x k) := by
  cases x with
  | ok a => exact hk a hx
  | error e => exact errorsOf_single (x := .error e) (p := p) hx

theorem allReported_both [Stays P] {x : Report t (In P)} {y : (u : TermTable) → Report u (In Q)} (hx : AllReported nm x)
    (hy : ∀ u, AllReported nm (y u)) : AllReported nm (x.both y) := by
  intro r hr
  replace hr := mem_errorsOf_map hr
  rw [errorsOf_both, List.mem_append] at hr
  exact hr.elim (hx r) (hy _ r)

theorem reportable_of {x : Report t F} {r : EncodeGaps} (hr : r ∈ errorsOf x.val) (hx : AllReported nm x) :
    r.Reportable nm := hx r hr

theorem allReported_ofMemAll {β : α → Type} {P : TermTable → (x : α) → β x → Prop} [∀ x, Stays fun X b => P X x b] : {xs : List α} →
    {f : (x : α) → x ∈ xs → (u : TermTable) → Report u (In fun X b => P X x b)} → (∀ x h u, AllReported nm (f x h u)) →
    {t : TermTable} → AllReported nm (Report.ofMemAll f (t := t))
  | [], _, _, _ => fun _ h => nomatch h
  | _ :: _, _, h, _ => fun r hr => by
    replace hr := mem_errorsOf_map hr
    rw [errorsOf_both, List.mem_append] at hr
    exact hr.elim (h _ _ _ r) (allReported_ofMemAll (fun y hy u => h y _ u) r)

end

/-- A type an encoding may meet: within `tb`, and in the layout where the solver has a sort for it. -/
structure Avail (tb : Nat) (L : Layout) (T : TypeTable) (t : Ty) : Prop where
  within : t.within tb = true
  has : t.sorted T = true → L.Has T t

instance {tb : Nat} {L : Layout} {t : Ty} : CoeFun (Avail tb L T t) (fun _ => t.sorted T = true → L.Has T t) := ⟨Avail.has⟩

section
variable {L : Layout}

theorem sorted_of_find (hL : SortedLayout L T) {t : Ty} {x : Nat × Nat} (h : L.find? t = some x) : t.sorted T = true := by
  simp only [Layout.find?_eq, Option.map_eq_some_iff] at h
  obtain ⟨⟨⟨u, m⟩, j⟩, hfind, -⟩ := h
  have hs := List.find?_some hfind
  have hu := eq_of_same (by simpa using hs)
  subst hu
  exact hL.types _ (List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some hfind))

theorem lacks_named {t : Ty} (h : t.within nm.types = true) (hs : t.sorted T = false) : (lacks T t).Named nm := by
  simp only [lacks, hs]
  exact ⟨h, nofun⟩

theorem sound_lacks {α : Type} {t : Ty} {o : Option α} (ha : Avail nm.types L T t) (hf : L.Has T t → o.isSome = true) :
    Sound nm (fun a => o = some a) (need (lacks T t) o) :=
  sound_need fun ho => lacks_named ha.within (Bool.eq_false_iff.2 fun hs => by have := hf (ha hs); simp [ho] at this)

theorem has_of_find (hL : SortedLayout L T) {t : Ty} (ha : Avail tb L T t) {x : Nat × Nat} (h : L.find? t = some x) : L.Has T t :=
  ha (sorted_of_find hL h)

end

section
variable (nm : Nameable) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T)))
    (H : List HandleSite)

def ClosureOk (t : Ty) (c : ClosureCode) : Prop := ∃ s ∈ sitesOf P t, s.2.site = c.key.site ∧ s.1 = c.key.Γ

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
  | k, a, _ => Avail nm.types L T (.dsl k a)

mutual
/-- A code is fit to encode with: its type is available, a function's every call is sound with fit results, and a
named dsl code names a declared or covered site. -/
def CodeOk : (a : Ty) → (coded L a).Code → Prop
  | .fn ps r, f => ∀ (t : TermTable) (ht : f.ok t) (xs : CodesIn L ps t), CodesOk ps xs.val → Avail nm.types L T r →
      SoundG nm (fun o => CodeOk r o.1.val) (f.run ht xs)
  | .dsl k a, c => DslOk nm L P ds H k a c
  | .int, _ => Avail nm.types L T .int
  | .span, _ => Avail nm.types L T .span
  | .bool, _ => Avail nm.types L T .bool
  | .str, _ => Avail nm.types L T .str
  | .point u, _ => Avail nm.types L T (.point u)
  | .id, _ => Avail nm.types L T .id
  | .param i, _ => Avail nm.types L T (.param i)
  | .list t, _ => Avail nm.types L T (.list t)
  | .bag t, _ => Avail nm.types L T (.bag t)
  | .tuple ts, _ => Avail nm.types L T (.tuple ts)
  | .adt i a, _ => Avail nm.types L T (.adt i a)
  | .table k v, _ => Avail nm.types L T (.table k v)
def CodesOk : (ts : List Ty) → (codeds L ts).Code → Prop
  | [], () => True
  | t :: ts, (c, cs) => CodeOk t c ∧ CodesOk ts cs
end

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite}

theorem codeOk_term : {a : Ty} → a.termCoded = true → Avail nm.types L T a →
    (c : (coded L a).Code) → CodeOk nm L P ds H a c
  | .fn .., h, _, _ => by simp [Ty.termCoded] at h
  | .dsl k a, h, ha, _ => by cases k <;> first | exact ha | simp [Ty.termCoded, Dsl.coding] at h
  | .int, _, ha, _ | .str, _, ha, _ | .point _, _, ha, _ | .id, _, ha, _ | .param _, _, ha, _ | .list _, _, ha, _ | .bag _, _, ha, _
  | .tuple _, _, ha, _ | .adt .., _, ha, _ | .table .., _, ha, _ | .span, _, ha, _ | .bool, _, ha, _ => ha

theorem avail_of_term : {a : Ty} → a.termCoded = true →
    {c : (coded L a).Code} → CodeOk nm L P ds H a c → Avail nm.types L T a
  | .fn .., h, _, _ => by simp [Ty.termCoded] at h
  | .dsl k a, h, _, ha => by cases k <;> first | exact ha | simp [Ty.termCoded, Dsl.coding] at h
  | .int, _, _, ha | .str, _, _, ha | .point _, _, _, ha | .id, _, _, ha | .param _, _, _, ha | .list _, _, _, ha | .bag _, _, _, ha
  | .tuple _, _, _, ha | .adt .., _, _, ha | .table .., _, _, ha | .span, _, _, ha | .bool, _, _, ha => ha

theorem codesOk_terms : {ts : List Ty} → termsCoded ts → (∀ a ∈ ts, Avail nm.types L T a) → (cs : (codeds L ts).Code) →
    CodesOk nm L P ds H ts cs
  | [], _, _, _ => trivial
  | _ :: _, h, ha, cs => ⟨codeOk_term (h _ (.head _)) (ha _ (.head _)) cs.1,
      codesOk_terms (fun a hm => h a (.tail _ hm)) (fun a hm => ha a (.tail _ hm)) cs.2⟩

section
variable {t : TermTable}

theorem codeOk_placed {pl : NodeRef} (hpl : nm.written pl) : {a : Ty} →
    {c : CodeIn L a t} → CodeOk nm L P ds H a c.val →
    CodeOk nm L P ds H a (CodeIn.placed pl a c).val
  | .fn _ _, _, h => fun u ht xs hxs ha => soundG_placed hpl (h u ht xs hxs ha)
  | .dsl _ _, _, h | .list _, _, h | .int, _, h | .str, _, h | .tuple _, _, h | .adt .., _, h
  | .param _, _, h | .bag _, _, h | .table .., _, h | .point _, _, h | .id, _, h | .span, _, h | .bool, _, h => h

theorem codesOk_append : {a b : List Ty} → (xs : CodesIn L a t) → (ys : CodesIn L b t) → CodesOk nm L P ds H a xs.val →
    CodesOk nm L P ds H b ys.val → CodesOk nm L P ds H (a ++ b) (CodesIn.append xs ys).val
  | [], _, _, _, _, h => h
  | _ :: _, _, xs, ys, h, h' => ⟨h.1, codesOk_append xs.tl ys h.2 h'⟩

theorem codeOk_var : {Γ : List Ty} → {a : Ty} → (v : Var Γ a) → (σ : CodesIn L Γ t) → CodesOk nm L P ds H Γ σ.val →
    CodeOk nm L P ds H a (lookupVar v σ).val
  | _ :: _, _, .here, _, h => h.1
  | _ :: _, _, .there v, σ, h => codeOk_var v σ.tl h.2

/-- A code whose results are terms is fit where each gap of its calls is reportable. -/
theorem codeOk_closed {ps : List Ty} {r : Ty} {f : {u : TermTable} → CodesIn L ps u → BuildE u (CondIn L r)}
    (h : ∀ {u} (xs : CodesIn L ps u), CodesOk nm L P ds H ps xs.val → Avail nm.types L T r → GapsOk nm (f xs))
    (hr : r.termCoded = true := by rfl) : CodeOk nm L P ds H (.fn ps r) (closed (t := t) f).val :=
  fun _ _ xs hxs ha => soundG_mono (h xs hxs ha) fun o _ => codeOk_term hr ha o.1.val

end
end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite}

theorem avail_int : Avail tb L T .int := ⟨rfl, fun _ => by simp only [Layout.HasWith]⟩
theorem avail_str : Avail tb L T .str := ⟨rfl, fun _ => by simp only [Layout.HasWith]⟩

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
variable {L : Layout} {D : Dsl → List Ty → Prop} {dsl : (k : Dsl) → (a : List Ty) → Option (Make (TmIn · (L.sort (.dsl k a))))}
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
variable {L : Layout}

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
    GapsOk nm (orGap (lacks T a) (G.defaultT L T a) : BuildE t (TmIn · (L.sort a))) := soundG_orGap (defaultT_isSome hL h hs)

end

section
variable {L : Layout} {t : TermTable}

structure Got (tb : Nat) (L : Layout) (T : TypeTable) (t : Ty) : Prop where
  has : L.Has T t
  sorted : t.sorted T = true
  within : t.within tb = true

theorem got_of_find (hL : SortedLayout L T) {t : Ty} (ha : Avail tb L T t) {x : Nat × Nat} (h : L.find? t = some x) : Got tb L T t :=
  ⟨has_of_find hL ha h, sorted_of_find hL h, ha.within⟩

theorem avail_of_got {t : Ty} (h : Got tb L T t) : Avail tb L T t := ⟨h.within, fun _ => h.1⟩

theorem foundOf_sound (hL : SortedLayout L T) {t : Ty} (ha : Avail nm.types L T t)
    (hf : L.Has T t → (L.find? t).isSome = true) :
    Sound nm (fun _ => Got nm.types L T t) (Found.of L T t) := by
  unfold Found.of; split
  · rename_i d n h; exact got_of_find hL ha h
  · rename_i h
    have := sound_lacks (o := L.find? t) ha hf
    rw [h] at this; exact this

theorem tupleD_sound (hL : SortedLayout L T) {ts : List Ty} (ha : Avail nm.types L T (.tuple ts)) :
    Sound nm (fun d => (∃ n, L.find? (.tuple ts) = some (d, n)) ∧ Got nm.types L T (.tuple ts)) (tupleD L T ts) := by
  unfold tupleD; split
  · rename_i d n h; exact ⟨⟨n, h⟩, got_of_find hL ha h⟩
  · rename_i h
    exact reportable_one (lacks_named ha.within (Bool.eq_false_iff.2 fun hs => by
      have := (Layout.HasWith_tuple.1 (ha hs)).2; simp [h] at this))

theorem variant_sound (hL : SortedLayout L T) {a : Ty} (ha : Avail nm.types L T a)
    (hf : L.Has T a → (L.find? a).isSome = true) {k : Nat}
    {fs : ArgsIn t} {hs : L.sort a = .dt (L.dtOf a)} : GapsOk nm (variant T a k fs hs) :=
  soundG_look (foundOf_sound hL ha hf) fun _ _ _ => soundG_ofG trivial

theorem has_adt {i : Nat} {a : List Ty} (h : L.Has T (.adt i a)) : (L.find? (.adt i a)).isSome = true := (Layout.HasWith_adt.1 h).2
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

theorem collD_sound (hL : SortedLayout L T) {c : Ty} {item : List Ty} (ha : Avail nm.types L T c)
    (hf : L.Has T c → (L.find? c).isSome = true ∧ (L.find? (.tuple (Ty.bool :: item))).isSome = true) :
    Sound nm (fun r => L.find? c = some (r.1, r.2.1) ∧ Got nm.types L T c) (collD L T c item) := by
  unfold collD
  cases hc : L.coll? c item with
  | some r =>
    obtain ⟨d, n, dt⟩ := r
    have h := (Layout.coll?_eq.1 hc).1
    exact ⟨h, got_of_find hL ha h⟩
  | none =>
    exact reportable_one (lacks_named ha.within (Bool.eq_false_iff.2 fun hs => by
      have := Layout.coll?_isSome.2 (hf (ha hs))
      rw [hc] at this; cases this))

theorem got_bag {a : Ty} (h : Got tb L T (.bag a)) : Got tb L T a ∧ (L.find? (.bag a)).isSome = true ∧
    (L.find? (.tuple [Ty.bool, a])).isSome = true :=
  have hh := Layout.HasWith_bag.1 h.1
  ⟨⟨hh.1, by simpa using h.2, by simpa using h.within⟩, hh.2.2, hh.2.1⟩

theorem got_list {a : Ty} (h : Got tb L T (.list a)) : Got tb L T a ∧ (L.find? (.list a)).isSome = true ∧
    (L.find? (.tuple [Ty.bool, a])).isSome = true :=
  have hh := Layout.HasWith_list.1 h.1
  ⟨⟨hh.1, by simpa using h.2, by simpa using h.within⟩, hh.2.2, hh.2.1⟩

theorem got_table {k w : Ty} (h : Got tb L T (.table k w)) : Got tb L T k ∧ Got tb L T w ∧ (L.find? (.table k w)).isSome = true ∧
    (L.find? (.tuple [Ty.bool, k, w])).isSome = true := by
  have hs := h.2
  have hw := Ty.within_table.1 h.within
  have hh := Layout.HasWith_table.1 h.1
  simp only [Ty.sorted_table, Bool.and_eq_true] at hs
  exact ⟨⟨hh.1, hs.1, hw.1⟩, ⟨hh.2.1, hs.2, hw.2⟩, hh.2.2.2, hh.2.2.1⟩

theorem got_mems {ts : List Ty} (h : Layout.HasWiths L (Layout.HasDsl L T) T ts)
    (hs : ∀ t ∈ ts, t.sorted T = true) (hw : ∀ t ∈ ts, t.within tb = true) : ∀ t ∈ ts, Got tb L T t :=
  fun t ht => ⟨h t ht, hs t ht, hw t ht⟩

theorem got_tuple {ts : List Ty} (h : Got tb L T (.tuple ts)) : ∀ t ∈ ts, Got tb L T t :=
  got_mems (Layout.HasWith_tuple.1 h.1).1 (by simpa [Ty.sorteds_iff] using h.2) (Ty.within_tuple.1 h.within)

theorem got_adt {i : Nat} {a : List Ty} (h : Got tb L T (.adt i a)) :
    ∀ v ∈ TypeDecl.altsAt T i a, ∀ t ∈ v.tys, Got tb L T t := by
  obtain ⟨hh, hs, hw⟩ := h
  have hv := (Layout.HasWith_adt.1 hh).1
  simp only [Ty.sorted_adt, List.all_eq_true] at hs
  exact fun v hv' t ht => ⟨hv v hv' t ht, hs v hv' t ht, TypeDecl.altsAt_within hw v hv' t ht⟩

theorem defaultItems_sound (hL : SortedLayout L T) {item : List Ty} (h : ∀ a ∈ item, Got nm.types L T a) :
    GapsOk nm (G.defaultItems L T item (t := t)) :=
  soundG_orGap (defaultsS_isSome hL fun a ha => ⟨(h a ha).has, (h a ha).sorted⟩)

theorem emptySlots_sound (hL : SortedLayout L T) {item : List Ty} (h : ∀ a ∈ item, Got nm.types L T a) (n : Nat) :
    GapsOk nm (G.emptySlots L T item n (t := t)) :=
  soundG_bind (defaultItems_sound hL h) fun _ _ _ => soundG_ofG trivial

theorem collOf_sound (hL : SortedLayout L T) {c : Ty} {item : List Ty} (S : SlotsIn t (item.map L.sort))
    (ha : Avail nm.types L T c)
    (hf : L.Has T c → (L.find? c).isSome = true ∧ (L.find? (.tuple (Ty.bool :: item))).isSome = true)
    {hs : L.sort c = .dt (L.dtOf c)} (hi : Got nm.types L T c → ∀ a ∈ item, Got nm.types L T a) :
    GapsOk nm (G.collOf L T c item S hs) :=
  soundG_look (collD_sound hL ha hf) fun _ _ hr =>
    soundG_bind (defaultItems_sound hL (hi hr.2)) fun _ _ _ => soundG_ofG trivial

theorem listOf_sound (hL : SortedLayout L T) {a : Ty} (items : TmsIn (L.sort a) t) (ha : Avail nm.types L T (.list a)) :
    GapsOk nm (G.listOf L T a items) :=
  soundG_look (collD_sound hL ha has_list_coll) fun _ _ hr =>
    soundG_bind (gapsOk_foundDefault hL (got_list hr.2).1.has (got_list hr.2).1.sorted) fun _ _ _ => soundG_ofG trivial

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite}

mutual
theorem encodePat_sound (hL : SortedLayout L T) : {a : Ty} → {Δ : List Ty} → {t : TermTable} → (p : Pat T a Δ) → (s : CodeIn L a t) →
    CodeOk nm L P ds H a s.val → SoundG nm (fun r => CodesOk nm L P ds H Δ r.2.val) (encodePat L p s)
  | _, _, _, .wild, _, _ | _, _, _, .int _, _, _ | _, _, _, .str _, _, _ | _, _, _, .bool _, _, _ => by
    rw [encodePat]; exact soundG_ofG trivial
  | _, _, _, .bind, _, h => by rw [encodePat]; exact soundG_ofG ⟨h, trivial⟩
  | _, _, _, @Pat.tuple _ ts _ ps, s, h => by
    rw [encodePat]
    exact soundG_look (foundOf_sound hL h has_tuple) fun F _ hd => soundG_build fun _ xs =>
      soundG_needs ⟨hd.within, nofun⟩ fun hc => encodePats_sound hL ps _
        (codesOk_terms hc (fun a ha => avail_of_got (got_tuple hd a ha)) _)
  | _, _, _, @Pat.ctor _ i args _ v ps, s, h => by
    rw [encodePat]
    refine soundG_look (foundOf_sound hL h has_adt) fun F _ hd => soundG_build fun _ xs =>
      soundG_needs ⟨Ty.within_tuple.2 (TypeDecl.altsAt_within hd.within _ (List.get_mem _ _)), nofun⟩ fun hc => ?_
    exact soundG_bind (encodePats_sound hL ps _ (codesOk_terms hc
      (fun a ha => avail_of_got (got_adt hd _ (List.get_mem _ _) a ha)) _)) fun _ _ hr => soundG_ofG hr
  | _, _, _, .as p, s, h => by
    rw [encodePat]
    exact soundG_bind (encodePat_sound hL p s h) fun _ _ hδ => soundG_pure (codesOk_append _ _ hδ ⟨h, trivial⟩)
theorem encodePats_sound (hL : SortedLayout L T) : {ts : List Ty} → {Δ : List Ty} → {t : TermTable} → (ps : Pats T ts Δ) →
    (ss : CodesIn L ts t) → CodesOk nm L P ds H ts ss.val → SoundG nm (fun r => CodesOk nm L P ds H Δ r.2.val)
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

theorem within_avails {ts : List Ty} (h : ∀ a ∈ ts, Avail tb L T a) : (Ty.tuple ts).within tb = true :=
  Ty.within_tuple.2 fun a ha => (h a ha).within

theorem slotTerms_sound {ps : List Ty} {r : Ty} {ss : List SmtSort} (hss : ps.map L.sort = ss)
    (hps : ∀ a ∈ ps, Avail nm.types L T a)
    (hr : Avail nm.types L T r) : {t : TermTable} → (f : CodeIn L (.fn ps r) t) → CodeOk nm L P ds H (.fn ps r) f.val →
    (S : List (Slot ss)) →
    (hS : SlotsValid t S) → GapsOk nm (slotTerms hss f S hS)
  | _, _, _, [], _ => soundG_pure trivial
  | _, f, hf, _ :: S, _ => soundG_needs ⟨within_avails hps, nofun⟩ fun hp =>
    soundG_bind (hf _ f.valid _ (codesOk_terms hp hps _) hr) fun h _ _ => soundG_termOf hr.within fun _ =>
      soundG_bind (slotTerms_sound hss hps hr (f.up h) hf S _) fun _ _ _ => soundG_pure trivial

theorem overSlots_sound {ps : List Ty} {r o : Ty} {ss : List SmtSort} {hss : ps.map L.sort = ss} {f : CodeIn L (.fn ps r) t}
    (hf : CodeOk nm L P ds H (.fn ps r) f.val) (hps : ∀ a ∈ ps, Avail nm.types L T a) (hr : Avail nm.types L T r)
    {S : SlotsIn t ss}
    {use : {u : TermTable} → SlotsIn u ss → TmsIn (L.sort r) u → Build u (TmIn · (L.sort o))} {ho : o.termCoded = true} :
    GapsOk nm (overSlots hss f S use ho) := soundG_bind (slotTerms_sound hss hps hr f hf _ _) fun _ _ _ => soundG_ofG trivial

theorem mapOver_sound (hL : SortedLayout L T) {ps : List Ty} {r : Ty} {ss : List SmtSort} {hss : ps.map L.sort = ss}
    {f : CodeIn L (.fn ps r) t} (hf : CodeOk nm L P ds H (.fn ps r) f.val) (hps : ∀ a ∈ ps, Avail nm.types L T a)
    (hr : Avail nm.types L T r)
    {S : SlotsIn t ss} {c : Ty} {item : List Ty} {N : SlotItems ss → Tm (L.sort r) → SlotItems (item.map L.sort)}
    {hN : ∀ {u xs q}, xs.Valid u → q.Valid u → (N xs q).Valid u} {hs : L.sort c = .dt (L.dtOf c)} {hc : c.termCoded = true}
    (ha : Avail nm.types L T c)
    (hfind : L.Has T c → (L.find? c).isSome = true ∧ (L.find? (.tuple (Ty.bool :: item))).isSome = true)
    (hi : Got nm.types L T c → ∀ a ∈ item, Got nm.types L T a) : GapsOk nm (mapOver T hss f S c item N hN hs hc) :=
  soundG_bind (slotTerms_sound hss hps hr f hf _ _) fun _ _ _ => soundG_bind (collOf_sound hL _ ha hfind hi) fun _ _ _ => soundG_ofG trivial

theorem viewOver_sound (hL : SortedLayout L T) {ss : List SmtSort} {S : SlotsIn t ss} {c : Ty} {item : List Ty}
    {N : SlotItems ss → SlotItems (item.map L.sort)} {hN : ∀ {u xs}, xs.Valid u → (N xs).Valid u} {hs : L.sort c = .dt (L.dtOf c)}
    {hc : c.termCoded = true} (ha : Avail nm.types L T c)
    (hfind : L.Has T c → (L.find? c).isSome = true ∧ (L.find? (.tuple (Ty.bool :: item))).isSome = true)
    (hi : Got nm.types L T c → ∀ a ∈ item, Got nm.types L T a) : GapsOk nm (viewOver T S c item N hN hs hc) :=
  soundG_build fun _ _ => soundG_bind (collOf_sound hL _ ha hfind hi) fun _ _ _ => soundG_pure trivial

theorem onBag_sound (hL : SortedLayout L T) {F : TermTable → Type} {p : {u : TermTable} → F u → Prop} {a : Ty} {b : TmIn t (L.sort (.bag a))}
    {k : {u : TermTable} → t.Le u → Nat → SlotsIn u [L.sort a] → BuildE u F} (hb : Avail nm.types L T (.bag a))
    (hk : ∀ {u} (h : t.Le u) dt S, Got nm.types L T a → SoundG nm p (k h dt S)) : SoundG nm p (onBag T a b k) :=
  soundG_look (collD_sound hL hb has_bag_coll) fun _ _ hr => soundG_after fun h S => hk h _ S (got_bag hr.2).1

theorem onTable_sound (hL : SortedLayout L T) {F : TermTable → Type} {p : {u : TermTable} → F u → Prop} {k v : Ty}
    {x : TmIn t (L.sort (.table k v))} {g : {u : TermTable} → t.Le u → Nat → SlotsIn u [L.sort k, L.sort v] → BuildE u F}
    (hx : Avail nm.types L T (.table k v))
    (hk : ∀ {u} (h : t.Le u) dt S, Got nm.types L T k → Got nm.types L T v → SoundG nm p (g h dt S)) :
    SoundG nm p (onTable T k v x g) :=
  soundG_look (collD_sound hL hx has_table_coll) fun _ _ hr => soundG_after fun h S => hk h _ S (got_table hr.2).1 (got_table hr.2).2.1

theorem avails1 {a : Ty} (h : Got tb L T a) : ∀ b ∈ [a], Avail tb L T b := by simpa using avail_of_got h
theorem avails2 {k v : Ty} (hk : Got tb L T k) (hv : Got tb L T v) : ∀ b ∈ [k, v], Avail tb L T b := by
  simpa using ⟨avail_of_got hk, avail_of_got hv⟩

theorem bagOver_sound (hL : SortedLayout L T) {a r o : Ty}
    {use : Nat → {u : TermTable} → SlotsIn u [L.sort a] → TmsIn (L.sort r) u → Build u (TmIn · (L.sort o))}
    {xs : CodesIn L [.bag a, .fn [a] r] t} {ho : o.termCoded = true} (hr : Avail nm.types L T r)
    (hxs : CodesOk nm L P ds H [.bag a, .fn [a] r] xs.val) : GapsOk nm (bagOver T a r o use xs ho) :=
  onBag_sound hL hxs.1 fun _ _ _ ha => overSlots_sound hxs.2.1 (avails1 ha) hr

theorem tableOver_sound (hL : SortedLayout L T) {k v r o : Ty}
    {use : Nat → {u : TermTable} → SlotsIn u [L.sort k, L.sort v] → TmsIn (L.sort r) u → Build u (TmIn · (L.sort o))}
    {xs : CodesIn L [.table k v, .fn [k, v] r] t} {ho : o.termCoded = true} (hr : Avail nm.types L T r)
    (hxs : CodesOk nm L P ds H [.table k v, .fn [k, v] r] xs.val) : GapsOk nm (tableOver T k v r o use xs ho) :=
  onTable_sound hL hxs.1 fun _ _ _ hk hv => overSlots_sound hxs.2.1 (avails2 hk hv) hr

theorem eqFns_build_sound : {t : TermTable} → {ts : List Ty} → {f : {u : TermTable} → (a : Ty) → a ∈ ts → BuildE u (EqIn (L.sort a))} →
    (∀ {u} a h, GapsOk nm (f (u := u) a h)) → GapsOk nm (EqFns.build ts f (t := t))
  | _, [], _, _ => soundG_pure trivial
  | _, _ :: _, _, h => soundG_bind (h _ _) fun _ _ _ => soundG_bind (eqFns_build_sound fun a _ => h a _) fun _ _ _ => soundG_pure trivial

theorem eqFnss_build_sound : {t : TermTable} → {vs : List (Alt Ty)} →
    {f : {u : TermTable} → (a : Alt Ty) → a ∈ vs → BuildE u (In (EqFns.Valid (L := L) (ts := a.tys)))} →
    (∀ {u} a h, GapsOk nm (f (u := u) a h)) → GapsOk nm (EqFnss.build vs f (t := t))
  | _, [], _, _ => soundG_pure trivial
  | _, _ :: _, _, h => soundG_bind (h _ _) fun _ _ _ => soundG_bind (eqFnss_build_sound fun a _ => h a _) fun _ _ _ => soundG_pure trivial

theorem eqFn_sound (hL : SortedLayout L T) : (a : Ty) → Avail nm.types L T a → {t : TermTable} → GapsOk nm
    (G.eqFn L T a (t := t))
  | .int, _, _ | .str, _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => by rw [G.eqFn]; exact soundG_pure trivial
  | .dsl _ _, ha, _ => by rw [G.eqFn]; split <;> first | exact soundG_pure trivial | exact soundG_gap ⟨ha.within, nofun⟩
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
  | .fn .., ha, _ | .param _, ha, _ => by rw [G.eqFn]; exact soundG_gap ⟨ha.within, nofun⟩
termination_by a => a.size T

theorem eqCode_sound (hL : SortedLayout L T) {a : Ty} {x y : CodeIn L a t} (hx : CodeOk nm L P ds H a x.val)
    (hw : a.within nm.types = true) :
    GapsOk nm (eqCode T a x y) := by
  have hf : GapsOk nm (G.eqFn L T a (t := t)) := by
    by_cases h : a.termCoded = true
    · exact eqFn_sound hL _ (avail_of_term h hx)
    · cases a with
      | dsl k a => rw [G.eqFn]; split <;> first | exact soundG_pure trivial | exact soundG_gap ⟨hw, nofun⟩
      | fn => rw [G.eqFn]; exact soundG_gap ⟨hw, nofun⟩
      | _ => simp [Ty.termCoded] at h
  exact soundG_bind hf fun _ _ _ => soundG_termOf hw fun _ => soundG_termOf hw fun _ => soundG_ofG trivial

theorem encodeBin_sound (hL : SortedLayout L T) {a b c : Ty} (op : BinOp T a b c) (x : CodeIn L a t) (y : CodeIn L b t)
    (hx : CodeOk nm L P ds H a x.val) (ha : a.within nm.types = true) (hc : Avail nm.types L T c) :
    SoundG nm (fun r => CodeOk nm L P ds H c r.val) (encodeBin op x y) := by
  cases op with
  | eq => exact soundG_bind (eqCode_sound hL hx ha) fun _ _ _ => soundG_pure hc
  | ne => exact soundG_bind (eqCode_sound hL hx ha) fun _ _ _ => soundG_ofG hc
  | add | sub | mul | div | mod | lt | le | gt | ge | and | or | concat => exact soundG_ofG hc

end

theorem sitesOf_mono {S S' : List (AnySite T)} (h : ∀ s ∈ S, s ∈ S') {t : Ty} {x : (Γ : List Ty) × StructureFreeSite T Γ t}
    (hx : x ∈ sitesOf S t) : x ∈ sitesOf S' t :=
  mem_sitesOf.2 (h _ (mem_sitesOf.1 hx))

structure Covers (tb : Nat) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) : Prop where
  sorted : SortedLayout L T
  sites : ∀ s ∈ P, (Ty.tuple s.1).within tb = true
  requests : ∀ e, ∀ sh ∈ externalShapesAt ds e P, Ty.sorteds T sh.key.fields = true →
    (Ty.tuple sh.key.fields).isStructureFree T = true → sh.key ∈ L.externals

def _root_.Tazuna.Ir.SendSite.Covered (L : Layout) (P : List (AnySite T)) (H : List HandleSite) (w : SendSite) : Prop :=
  (∀ n r e i j, HandleSite.ownCommand n r e i j ∈ w.handlesIn H →
    ∀ s ∈ sitesOf (w.sitesIn P) (Ty.fn [Ty.result Ty.nil j] (.list e)), Ty.sorteds T [i, .tuple s.1] = true →
      (Ty.tuple [i, .tuple s.1]).isStructureFree T = true → OwnKey.command e n i j ⟨s.2.site, s.1⟩ ∈ L.owns) ∧
  (∀ n r e i o, HandleSite.ownQuery n r i o ∈ w.handlesIn H →
    ∀ s ∈ sitesOf (w.sitesIn P) (Ty.fn [o] (.list e)), Ty.sorteds T [i, .tuple s.1] = true →
      (Ty.tuple [i, .tuple s.1]).isStructureFree T = true → OwnKey.query e n i o ⟨s.2.site, s.1⟩ ∈ L.owns)

theorem sitesIn_mono {w : SendSite} {P P' : List (AnySite T)} (h : ∀ s ∈ P', s ∈ P) : ∀ s ∈ w.sitesIn P', s ∈ w.sitesIn P := by
  intro s hs
  unfold SendSite.sitesIn at hs ⊢
  split at hs <;> simp_all [List.mem_filter]

theorem handlesIn_mono {w : SendSite} {H H' : List HandleSite} (h : ∀ x ∈ H', x ∈ H) :
    ∀ x ∈ w.handlesIn H', x ∈ w.handlesIn H := by
  intro x hx
  unfold SendSite.handlesIn at hx ⊢
  split at hx <;> simp_all

theorem sitesIn_sub {w : SendSite} {P : List (AnySite T)} {s : AnySite T} (h : s ∈ w.sitesIn P) : s ∈ P := by
  unfold SendSite.sitesIn at h
  split at h
  · exact (List.mem_filter.1 h).1
  · exact h

theorem SendSite.Covered.mono {L : Layout} {P P' : List (AnySite T)} {H H' : List HandleSite} {w : SendSite}
    (hw : w.Covered L P H) (hP : ∀ s ∈ P', s ∈ P) (hH : ∀ x ∈ H', x ∈ H) : w.Covered L P' H' :=
  ⟨fun n r e i j hh s hs => hw.1 n r e i j (handlesIn_mono hH _ hh) s (sitesOf_mono (sitesIn_mono hP) hs),
    fun n r e i o hh s hs => hw.2 n r e i o (handlesIn_mono hH _ hh) s (sitesOf_mono (sitesIn_mono hP) hs)⟩

section
variable {L : Layout} {t : TermTable}

theorem tupleD_of_find {ts : List Ty} (h : (L.find? (.tuple ts)).isSome = true) : ∃ d, tupleD L T ts = .ok d := by
  obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 h
  exact ⟨d, by simp [tupleD, hd]⟩

theorem lacksKind_named {name : String} {fields : List Ty} (hw : (Ty.tuple fields).within nm.types = true)
    (h : Ty.sorteds T fields = true → (Ty.tuple fields).isStructureFree T = true → False) :
    (lacksKind T name fields).Named nm := by
  unfold lacksKind
  split
  · exact ⟨hw, nofun⟩
  · split
    · rename_i h1 h2; exact h h2 (by simpa using h1)
    · exact ⟨hw, nofun⟩

theorem mem_of_findIdx {α : Type} {p : α → Bool} {xs : List α} {k : Nat} (h : xs.findIdx? p = some k) :
    ∃ x ∈ xs, p x = true := by
  have : (xs.findIdx? p).isSome = true := by simp [h]
  simpa [List.findIdx?_isSome, List.any_eq_true] using this

theorem sound_needLazy {α : Type} {r : Unit → EncodeGap} {o : Option α} (h : o = none → (r ()).Named nm) :
    Sound nm (fun a => o = some a) (needLazy r o) := by rw [needLazy_eq]; exact sound_need h

theorem findIdx_lacksKind {α : Type} [BEq α] [ReflBEq α] {key : α} {xs : List α} {name : String} {fields : List Ty}
    (hw : (Ty.tuple fields).within nm.types = true)
    (hk : Ty.sorteds T fields = true → (Ty.tuple fields).isStructureFree T = true → key ∈ xs) (hn : xs.findIdx? (· == key) = none) :
    (lacksKind T name fields).Named nm :=
  lacksKind_named hw fun h1 h2 => by
    have : (xs.findIdx? (· == key)).isSome = true := by
      simpa [List.findIdx?_isSome, List.any_eq_true] using ⟨key, hk h1 h2, BEq.rfl⟩
    simp [hn] at this

theorem externalT_sound (hL : SortedLayout L T) (key : ExternalKey) (payload : TmIn t (L.sort key.payload)) (ens response : ArgsIn t)
    (he : Avail nm.types L T (.dsl .request [key.event]))
    (hk : Ty.sorteds T key.fields = true → (Ty.tuple key.fields).isStructureFree T = true → key ∈ L.externals)
    (hw : (Ty.tuple key.fields).within nm.types = true) : GapsOk nm (externalT T key payload ens response) := by
  refine soundG_look (foundOf_sound hL he fun h => (Layout.HasWith_dsl.1 h).2) fun _ _ hd => soundG_look
    (sound_needLazy (findIdx_lacksKind hw fun h1 h2 => List.mem_filter.2 ⟨hk h1 h2, by simp [Ty_same_self]⟩))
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
    (he : Avail nm.types L T (.dsl .request [key.event]))
    (hk : Ty.sorteds T key.fields = true → (Ty.tuple key.fields).isStructureFree T = true → key ∈ L.owns)
    (hw : (Ty.tuple key.fields).within nm.types = true) : GapsOk nm (ownT T key payload response) := by
  refine soundG_look (foundOf_sound hL he fun h => (Layout.HasWith_dsl.1 h).2) fun _ _ hd => soundG_look
    (sound_needLazy (findIdx_lacksKind hw fun h1 h2 => List.mem_filter.2 ⟨hk h1 h2, by simp [Ty_same_self]⟩))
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

theorem closure_within (hC : Covers tb L P ds) {a : Ty} {c : ClosureCode} (h : ClosureOk P a c) :
    (Ty.tuple c.key.Γ).within tb = true := by
  obtain ⟨s, hs, -, hΓ⟩ := h
  rw [← hΓ]
  exact hC.sites _ (mem_sitesOf.1 hs)

theorem avail_bool : Avail tb L T Ty.bool := ⟨rfl, fun _ => by simp only [Layout.HasWith]⟩

theorem lookupCode_sound (hL : SortedLayout L T) {k v : Ty} (x : TmIn t (L.sort (.table k v))) (key : TmIn t (L.sort k))
    (h : Avail nm.types L T (.table k v)) : SoundG nm (fun _ => Got nm.types L T (.table k v))
    (G.lookupCode L T k v x key) :=
  soundG_look (collD_sound hL h has_table_coll) fun _ _ hr => soundG_bind (eqFn_sound hL k (avail_of_got (got_table hr.2).1)) fun _ _ _ =>
    soundG_bind (gapsOk_foundDefault hL (got_table hr.2).2.1.has (got_table hr.2).2.1.sorted) fun _ _ _ => soundG_ofG hr.2

/-- The type of a result's error is there wherever the result's type is, its value's type being sorted. -/
theorem avail_error {a e : Ty} (hr : Avail tb L T (Ty.result a e)) (ha : a.sorted T = true) : Avail tb L T e :=
  ⟨(Ty.within_result_args hr.within).2, fun he =>
    (Layout.HasWith_adt.1 (hr (by simp [Ty.result, ha, he]))).1 ⟨"Error", [⟨none, e⟩]⟩ (by simp) e (by simp)⟩

theorem pickCode_sound (hL : SortedLayout L T) {lt : {u : TermTable} → TmIn u .int → TmIn u .int → Build u (TmIn · .bool)} {a : Ty}
    {b : TmIn t (L.sort (.bag a))} {f : CodeIn L (.fn [a] .int) t} (hb : Avail nm.types L T (.bag a))
    (hf : CodeOk nm L P ds H (.fn [a] .int) f.val) (hr : Avail nm.types L T (Ty.result a Ty.pickError)) :
    GapsOk nm (pickCode T lt a b f) :=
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

set_option hygiene false in
/-- Closes `t.within tb = true` for a type built from a primitive's type arguments, from `hw`, the primitive's own
type being within `tb`. -/
macro "prim_within" : tactic => `(tactic| (
  simp only [Prim.ty, Prim.sig, List.map, Ty.inst, Ty.insts, Ty.instss, Ty.instFields, Ty.within_fn, Ty.within_table,
    Ty.within_bag, Ty.within_list, Ty.within_dsl, Ty.within_tuple, Ty.within_adt, Ty.result, Ty.nil, Ty.option, Ty.pickError,
    List.mem_cons, List.not_mem_nil, forall_eq_or_imp, or_false, forall_eq, Alt.tys, List.map_cons, List.map_nil,
    implies_true, and_true, true_and, Unencodable.within] at hw ⊢
  simp_all))

def HandleOk (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite) (h : HandleSite) : Prop :=
  h ∈ H ∧ (h.kind.isExternal = true → Declares ds h)

theorem avail_bag_item {a : Ty} (h : Avail tb L T (.bag a)) : Avail tb L T a :=
  ⟨by simpa using h.within, fun hs => (Layout.HasWith_bag.1 (h (by simpa using hs))).1⟩

theorem avail_table_value {k v : Ty} (h : Avail tb L T (.table k v)) (hk : Got tb L T k) : Avail tb L T v :=
  ⟨(Ty.within_table.1 h.within).2, fun hs => (Layout.HasWith_table.1 (h (by simp [hk.sorted, hs]))).2.1⟩

theorem external_key (hC : Covers tb L P ds) {e : Ty} {key : ExternalKey} (h : ∃ sh ∈ externalShapesAt ds e P, sh.key = key)
    (hs : Ty.sorteds T key.fields = true) (hd : (Ty.tuple key.fields).isStructureFree T = true) : key ∈ L.externals := by
  obtain ⟨sh, hsh, rfl⟩ := h
  exact hC.requests _ sh hsh hs hd

/-- A request to an own command makes a key of the layout: its handle's declaration and its closure's site are covered. -/
theorem ownCommand_key {w : SendSite} (hw : w.Covered L P H) {n : HandleName} {r e i j : Ty} {oa : ClosureCode}
    (hn : HandleSite.ownCommand n r e i j ∈ w.handlesIn H) (ho : ClosureOk (w.sitesIn P) (.fn [Ty.result Ty.nil j] (.list e)) oa)
    (hs : Ty.sorteds T (OwnKey.command e n i j oa.key).fields = true)
    (hd : (Ty.tuple (OwnKey.command e n i j oa.key).fields).isStructureFree T = true) : OwnKey.command e n i j oa.key ∈ L.owns := by
  obtain ⟨s, hs', hsite, hΓ⟩ := ho
  obtain ⟨⟨site, Γ⟩, env⟩ := oa
  simp only at hsite hΓ hs hd ⊢
  subst hsite hΓ
  exact hw.1 n r _ _ _ hn s hs' hs hd

theorem ownQuery_key {w : SendSite} (hw : w.Covered L P H) {n : HandleName} {r e i o : Ty} {oa : ClosureCode}
    (hn : HandleSite.ownQuery n r i o ∈ w.handlesIn H) (ho : ClosureOk (w.sitesIn P) (.fn [o] (.list e)) oa)
    (hs : Ty.sorteds T (OwnKey.query e n i o oa.key).fields = true)
    (hd : (Ty.tuple (OwnKey.query e n i o oa.key).fields).isStructureFree T = true) : OwnKey.query e n i o oa.key ∈ L.owns := by
  obtain ⟨s, hs', hsite, hΓ⟩ := ho
  obtain ⟨⟨site, Γ⟩, env⟩ := oa
  simp only at hsite hΓ hs hd ⊢
  subst hsite hΓ
  exact hw.2 n r _ _ _ hn s hs' hs hd

theorem own_within (hC : Covers tb L P ds) {i a : Ty} (hi : i.within tb = true) {oa : ClosureCode} (ho : ClosureOk P a oa) :
    (Ty.tuple [i, .tuple oa.key.Γ]).within tb = true :=
  Ty.within_tuple.2 (List.forall_mem_cons.2 ⟨hi, List.forall_mem_cons.2 ⟨closure_within hC ho, nofun⟩⟩)

theorem requestCommand_sound (hC : Covers nm.types L P ds) {w : SendSite} {args : List Ty}
    (lit : Prim.requestCommand.Lit)
    (h : Prim.requestCommand.ok T args = true) (hw : w.Covered L P H) {c : CodeIn L (Prim.requestCommand.ty.inst args) t} (hc : primCode L .requestCommand lit args h = .ok c)
    {u : TermTable} (hu : Fn.ok c.val u) {xs : CodesIn L [.dsl .ownCommand [argOf args 0, argOf args 1, argOf args 2, argOf args 3], argOf args 2,
      .dsl .closure [.fn [Ty.result Ty.nil (argOf args 3)] (.list (argOf args 1))]] u} (hx : CodesOk nm L P ds H _ xs.val)
    (hi : (argOf args 2).within nm.types = true)
    (hn : CodeOk nm L P ds (w.handlesIn H) (.dsl .ownCommand [argOf args 0, argOf args 1, argOf args 2, argOf args 3]) xs.val.1)
    (ho : ClosureOk (w.sitesIn P) (.fn [Ty.result Ty.nil (argOf args 3)] (.list (argOf args 1))) xs.val.2.2.1)
    (hr : Avail nm.types L T (Prim.requestCommand.sig.ret.inst args)) :
    SoundG nm (fun o => CodeOk nm L P ds H (Prim.requestCommand.sig.ret.inst args) o.1.val) (Fn.run c.val hu xs) := by
  cases hc
  exact soundG_mono (soundG_termOf (F := CondIn L _) hi fun _ => soundG_bind (ownT_sound hC.sorted _ _ _ hr (ownCommand_key hw hn ho)
    (own_within hC hi hx.2.2.1)) fun _ _ _ => soundG_ofG (p := fun _ => True) trivial) fun o _ => codeOk_term rfl hr o.1.val

theorem requestQuery_sound (hC : Covers nm.types L P ds) {w : SendSite} {args : List Ty} (lit : Prim.requestQuery.Lit)
    (h : Prim.requestQuery.ok T args = true) (hw : w.Covered L P H) {c : CodeIn L (Prim.requestQuery.ty.inst args) t} (hc : primCode L .requestQuery lit args h = .ok c)
    {u : TermTable} (hu : Fn.ok c.val u) {xs : CodesIn L [.dsl .ownQuery [argOf args 0, argOf args 2, argOf args 3], argOf args 2,
      .dsl .closure [.fn [argOf args 3] (.list (argOf args 1))]] u} (hx : CodesOk nm L P ds H _ xs.val)
    (hi : (argOf args 2).within nm.types = true)
    (hn : CodeOk nm L P ds (w.handlesIn H) (.dsl .ownQuery [argOf args 0, argOf args 2, argOf args 3]) xs.val.1)
    (ho : ClosureOk (w.sitesIn P) (.fn [argOf args 3] (.list (argOf args 1))) xs.val.2.2.1)
    (hr : Avail nm.types L T (Prim.requestQuery.sig.ret.inst args)) :
    SoundG nm (fun o => CodeOk nm L P ds H (Prim.requestQuery.sig.ret.inst args) o.1.val) (Fn.run c.val hu xs) := by
  cases hc
  exact soundG_mono (soundG_termOf (F := CondIn L _) hi fun _ => soundG_bind (ownT_sound hC.sorted _ _ _ hr (ownQuery_key hw hn ho)
    (own_within hC hi hx.2.2.1)) fun _ _ _ => soundG_ofG (p := fun _ => True) trivial) fun o _ => codeOk_term rfl hr o.1.val

theorem primCode_sound (hC : Covers nm.types L P ds) (p : Prim) (lit : p.Lit) (args : List Ty) (h : p.ok T args = true)
    (hp : ∀ x ∈ handleOf p args lit, HandleOk ds H x) (hany : p.sends = true → (⟨none, none⟩ : SendSite).Covered L P H)
    (hw : (p.ty.inst args).within nm.types = true) :
    Sound nm (fun c => CodeOk nm L P ds H (p.ty.inst args) c.val) (primCode L p lit args h (t := t)) := by
  have hL := hC.sorted
  match p, args, h, hw with
  | .length, _, _, _ | .dateFromEpochDay, _, _, _ | .dateAddDays, _, _, _ | .dateDaysBetween, _, _, _
  | .durationMilliseconds, _, _, _ | .durationSeconds, _, _, _ | .durationMinutes, _, _, _ | .durationHours, _, _, _
  | .durationAdd, _, _, _ | .instantAdd, _, _, _ | .instantDiff, _, _, _ | .instantIsBefore, _, _, _ | .instantIsAfter, _, _, _
  | .rule, _, _, _ => exact codeOk_closed fun _ _ _ => soundG_ofG trivial
  | .require, args, _, hw =>
    exact codeOk_closed fun _ hx hr => soundG_bind (hx.2.2.1 _ _ .nil trivial hr) fun _ _ _ => soundG_termOf (by prim_within) fun _ =>
      soundG_bind (variant_sound hL hr has_adt) fun _ _ _ => soundG_ofG trivial
  | .bagSize, args, _, _ => exact codeOk_closed fun _ hx _ => onBag_sound hL hx.1 fun _ _ _ _ => soundG_ofG trivial
  | .bagFilter, args, _, _ | .bagCount, args, _, _ | .bagAny, args, _, _ | .bagAll, args, _, _ =>
    exact codeOk_closed fun _ hx _ => bagOver_sound hL avail_bool hx
  | .bagSum, args, _, _ => exact codeOk_closed fun _ hx _ => bagOver_sound hL avail_int hx
  | .bagMap, args, _, hw =>
    exact codeOk_closed fun _ hx hr => onBag_sound hL hx.1 fun _ _ _ ha => mapOver_sound hL hx.2.1 (avails1 ha) (avail_bag_item hr)
      (hN := by exact fun _ hq => ⟨hq, trivial⟩) hr has_bag_coll fun h => by simpa using (got_bag h).1
  | .bagInsert, args, _, hw =>
    exact codeOk_closed fun _ hx _ => soundG_termOf (by prim_within) fun _ => soundG_build fun _ _ =>
      onBag_sound hL hx.1 fun _ _ _ _ => soundG_ofG trivial
  | .bagContains, args, _, hw =>
    exact codeOk_closed fun _ hx _ => soundG_bind (eqFn_sound hL _ (avail_bag_item hx.1)) fun _ _ _ => soundG_termOf (by prim_within) fun _ =>
      onBag_sound hL hx.1 fun _ _ _ _ => soundG_ofG trivial
  | .bagMinBy, args, _, _ | .bagMaxBy, args, _, _ => exact codeOk_closed fun _ hx hr => pickCode_sound hL hx.1 hx.2.1 hr
  | .tableNew, args, _, _ =>
    exact codeOk_closed fun _ _ hr => soundG_look (collD_sound hL hr has_table_coll) fun _ _ hc =>
      soundG_bind (emptySlots_sound hL (by simpa using ⟨(got_table hc.2).1, (got_table hc.2).2.1⟩) _) fun _ _ _ => soundG_ofG trivial
  | .tableSize, args, _, hw => exact codeOk_closed fun _ hx _ => onTable_sound hL hx.1 fun _ _ _ _ _ => soundG_ofG trivial
  | .tableFilter, args, _, _ | .tableCount, args, _, _ | .tableAny, args, _, _ | .tableAll, args, _, _ =>
    exact codeOk_closed fun _ hx _ => tableOver_sound hL avail_bool hx
  | .tableMap, args, _, hw =>
    exact codeOk_closed fun _ hx hr => onTable_sound hL hx.1 fun _ _ _ hk hv => mapOver_sound hL hx.2.1 (avails2 hk hv)
      (avail_table_value hr hk) (hN := by exact fun hx hq => ⟨hx.1, hq, trivial⟩) hr has_table_coll
      fun h => by simpa using ⟨(got_table h).1, (got_table h).2.1⟩
  | .tableKeys, args, _, _ =>
    exact codeOk_closed fun _ hx hr => onTable_sound hL hx.1 fun _ _ _ _ _ => viewOver_sound hL (hN := by exact fun hx => ⟨hx.1, trivial⟩) hr
      has_bag_coll fun h => by simpa using (got_bag h).1
  | .tableValues, args, _, _ =>
    exact codeOk_closed fun _ hx hr => onTable_sound hL hx.1 fun _ _ _ _ _ => viewOver_sound hL (hN := by exact fun hx => ⟨hx.2.1, trivial⟩) hr
      has_bag_coll fun h => by simpa using (got_bag h).1
  | .tableRemove, args, _, hw =>
    exact codeOk_closed fun _ hx _ => soundG_look (collD_sound hL hx.1 has_table_coll) fun _ _ hc =>
      soundG_bind (eqFn_sound hL _ (avail_of_got (got_table hc.2).1)) fun _ _ _ => soundG_termOf (by prim_within) fun _ =>
        onTable_sound hL hx.1 fun _ _ _ _ _ => soundG_ofG trivial
  | .tableInsert, args, _, hw =>
    exact codeOk_closed fun _ hx _ => soundG_look (collD_sound hL hx.1 has_table_coll) fun _ _ hc =>
      soundG_bind (eqFn_sound hL _ (avail_of_got (got_table hc.2).1)) fun _ _ _ => soundG_termOf (by prim_within) fun _ =>
        soundG_termOf (by prim_within) fun _ => onTable_sound hL hx.1 fun _ _ _ _ _ => soundG_ofG trivial
  | .bagFromList, args, _, _ =>
    exact codeOk_closed fun _ hx hr => soundG_look (collD_sound hL hx.1 has_list_coll) fun _ _ _ => soundG_build fun _ _ =>
      soundG_bind (collOf_sound hL _ hr has_bag_coll fun h => by simpa using (got_bag h).1) fun _ _ _ => soundG_pure trivial
  | .tableFromList, args, _, hw =>
    exact codeOk_closed fun _ hx hr => soundG_look (collD_sound hL hr has_table_coll) fun _ _ hc =>
      soundG_look (collD_sound hL hx.1 has_list_coll) fun _ _ hl =>
      soundG_bind (eqFn_sound hL _ (avail_of_got (got_table hc.2).1)) fun _ _ _ =>
      soundG_look (tupleD_sound hL (avail_of_got (got_list hl.2).1)) fun _ _ _ =>
      soundG_bind (emptySlots_sound hL (by simpa using ⟨(got_table hc.2).1, (got_table hc.2).2.1⟩) _) fun _ _ _ => soundG_ofG trivial
  | .tableGet, args, _, hw =>
    exact codeOk_closed fun _ hx hr => soundG_termOf (by prim_within) fun _ => soundG_bind (lookupCode_sound hL _ _ hx.1) fun _ _ hc =>
      soundG_bind (variant_sound hL hr has_adt) fun _ _ _ =>
      soundG_bind (variant_sound hL (avail_error hr (got_table hc).2.1.sorted) has_adt) fun _ _ _ =>
      soundG_bind (variant_sound hL hr has_adt) fun _ _ _ => soundG_ofG trivial
  | .tableLookup, args, _, hw =>
    exact codeOk_closed fun _ hx hr => soundG_termOf (by prim_within) fun _ => soundG_bind (lookupCode_sound hL _ _ hx.1) fun _ _ hc =>
      soundG_needs ⟨by prim_within, nofun⟩ fun hv =>
      soundG_bind (hx.2.2.2.1 _ _ (.cons (.ofTerm hv _) .nil) ⟨codeOk_term hv (avail_of_got (got_table hc).2.1) _, trivial⟩ hr) fun _ _ _ =>
      soundG_termOf (by prim_within) fun _ => soundG_bind (variant_sound hL hr has_adt) fun _ _ _ => soundG_ofG trivial
  | .fresh, _, _, _ | .outsideId, _, _, _ =>
    exact codeOk_closed fun _ _ hr => soundG_bind (variant_sound hL hr Layout.HasWith_id.1) fun _ _ _ => soundG_ofG trivial
  | .externalCommand, args, h, _ => match args, ok_length h with
    | [_, _, _], _ => exact fun _ _ _ _ _ => soundG_ofG ((hp _ rfl).2 rfl)
  | .externalQuery, args, h, _ => match args, ok_length h with
    | [_, _], _ => exact fun _ _ _ hx _ => soundG_ofG ⟨(hp _ rfl).2 rfl, hx.1⟩
  | .command, args, h, _ => match args, ok_length h with
    | [_, _, _, _, _], _ => exact fun _ _ _ _ _ => soundG_ofG (hp _ rfl).1
  | .query, args, h, _ => match args, ok_length h with
    | [_, _, _, _], _ => exact fun _ _ _ _ _ => soundG_ofG (hp _ rfl).1
  | .ownCommand, args, h, _ => match args, ok_length h with
    | [_, _, _, _], _ => exact fun _ _ _ _ _ => soundG_ofG (hp _ rfl).1
  | .ownQuery, args, h, _ => match args, ok_length h with
    | [_, _, _], _ => exact fun _ _ _ _ _ => soundG_ofG (hp _ rfl).1
  | .requestExternalCommand, args, _, hw =>
    have hi : ((Ty.param 1).inst args).within nm.types = true := by prim_within
    refine codeOk_closed fun xs hx hr => soundG_termOf hi fun _ => soundG_bind (externalT_sound hL _ _ _ _ hr (fun hs hd => ?_)
      (Ty.within_tuple.2 fun a ha => ?_)) fun _ _ _ => soundG_ofG trivial
    · exact external_key hC (requestExternalCommand_shape hx.1 hx.2.2.1 hd) hs hd
    · simp only [ExternalKey.fields, Ensures.keyΓ, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact hi
      · rfl
      · exact closure_within hC hx.2.2.1
  | .requestExternalQuery, args, _, hw =>
    have hi : ((Ty.param 1).inst args).within nm.types = true := by prim_within
    refine codeOk_closed fun xs hx hr => soundG_termOf hi fun _ => soundG_bind (externalT_sound hL _ _ _ _ hr (fun hs hd => ?_)
      (Ty.within_tuple.2 fun a ha => ?_)) fun _ _ _ => soundG_ofG trivial
    · exact external_key hC (requestExternalQuery_shape hx.1.1 hx.1.2 hx.2.2.1 hd) hs hd
    · simp only [ExternalKey.fields, Ensures.keyΓ, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact hi
      · exact closure_within hC hx.1.2
      · exact closure_within hC hx.2.2.1
  | .requestCommand, args, h, hw =>
    exact fun _ hu xs hx hr => requestCommand_sound hC lit h (hany rfl) rfl hu hx (by prim_within) hx.1 hx.2.2.1 hr
  | .requestQuery, args, h, hw =>
    exact fun _ hu xs hx hr => requestQuery_sound hC lit h (hany rfl) rfl hu hx (by prim_within) hx.1 hx.2.2.1 hr
  | .spec, _, _, hw | .service, _, _, hw | .anyService, _, _, hw | .machine, _, _, hw | .timers, _, _, hw
  | .noTimers, _, _, hw | .lateByAtMost, _, _, hw | .unbounded, _, _, hw | .reaction, _, _, hw
  | .external, _, _, hw | .topic, _, _, hw | .declareCommand, _, _, hw | .declareQuery, _, _, hw
  | .declareOwnCommand, _, _, hw | .declareOwnQuery, _, _, hw | .declareTopic, _, _, hw | .declareExternalCommand, _, _, hw
  | .declareExternalQuery, _, _, hw | .subscribe, _, _, hw | .model, _, _, hw | .scope, _, _, hw | .bounds, _, _, hw
  | .values, _, _, hw | .valuesFor, _, _, hw | .explore, _, _, hw | .search, _, _, hw | .commandInput, _, _, hw
  | .queryInput, _, _, hw | .topicInput, _, _, hw | .externalCommandInput, _, _, hw | .externalQueryInput, _, _, hw
  | .budgets, _, _, hw | .bound, _, _, hw | .instancesBound, _, _, hw | .deadline, _, _, hw => exact reportable_one ⟨rfl, nofun⟩
  | .outside, _, _, _ => exact fun _ _ _ _ _ => soundG_ofG trivial

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite} {t : TermTable}

/-- A call: `R` is what the called code asks of the arguments' codes. -/
theorem call_sound {G Γ ps : List Ty} {r : Ty} (gs : GlobalsIn L G t) (σ : CodesIn L Γ t) (f : Expr T G Γ (.fn ps r))
    (args : Exprs T G Γ ps) {R : (codeds L ps).Code → Prop}
    (hf : SoundG nm (fun o => ∀ u (hu : o.1.val.ok u) (xs : CodesIn L ps u), R xs.val →
      SoundG nm (fun q => CodeOk nm L P ds H r q.1.val) (o.1.val.run hu xs)) (encode f gs σ))
    (hargs : ∀ {u} (h : t.Le u), SoundG nm (fun o => R o.1.val) (encodes args (gs.lift h) (σ.lift h))) :
    SoundG nm (fun o => CodeOk nm L P ds H r o.1.val) (encode (.call f args) gs σ) := by
  rw [encode]
  exact soundG_both hf hargs fun _ a h2 b ha hb => soundG_bind (ha _ (a.1.up h2).valid b.1 hb) fun _ _ hr => soundG_ofG hr

theorem prim_placed {G Γ : List Ty} (gs : GlobalsIn L G t) (σ : CodesIn L Γ t) {p : Prim} {args : List Ty}
    {hp : p.ok T args = true} {pl : PrimAt p} (hpl : nm.written pl.ref) {c : CodeIn L (p.ty.inst args) t}
    (hc : primCode L p pl.lit args hp = .ok c) :
    SoundG nm (fun o => o.1.val = (CodeIn.placed pl.ref _ c).val) (encode (.prim p args hp pl) gs σ) := by
  rw [encode]
  exact soundG_placed hpl (soundG_look (P := (· = c)) (by rw [hc]; rfl) fun _ _ h => by subst h; exact soundG_ofG rfl)

theorem handleCall_sound {G Γ ps : List Ty} {r : Ty} (gs : GlobalsIn L G t) (σ : CodesIn L Γ t) (f : Expr T G Γ (.fn ps r))
    (args : Exprs T G Γ ps) (hf : f.Placed nm.written) {h : HandleSite} (hh : handleAt f args = some h)
    (hok : HandleOk ds H h)
    (hargs : ∀ {u} (h : t.Le u), SoundG nm (fun o => CodesOk nm L P ds H ps o.1.val) (encodes args (gs.lift h) (σ.lift h))) :
    SoundG nm (fun o => CodeOk nm L P ds H r o.1.val) (encode (.call f args) gs σ) := by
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

theorem ExprAt.tys_head {G Γ : List Ty} {t : Ty} (e : Expr T G Γ t) : t ∈ ExprAt.tys e := by
  cases e <;> simp [ExprAt.tys]

theorem ExprsAt.mem_tys {G Γ : List Ty} : {ts : List Ty} → (es : Exprs T G Γ ts) → ∀ t ∈ ts, t ∈ ExprsAt.tys es
  | _, .nil, _, h => nomatch h
  | _, .cons e es, t, h => by
    cases h with
    | head => simp [ExprsAt.tys, ExprAt.tys_head]
    | tail _ h => simp [ExprsAt.tys, ExprsAt.mem_tys es t h]

/-- What the encoded globals hold for one. -/
def globalAt : {G : List Ty} → {a : Ty} → Var G a → (globalCodes L G).Code → Except EncodeGaps ((coded L a).Code × Tm .bool)
  | _ :: _, _, .here, (r, _) => r
  | _ :: _, _, .there v, (_, gs) => globalAt v gs

theorem sound_globalCode : {G : List Ty} → {a : Ty} → {p : (coded L a).Code → Prop} → (v : Var G a) → (gs : GlobalsIn L G t) →
    Sound nm (fun r => p r.1) (globalAt v gs.val) → Sound nm (fun r => p r.1.val) (globalCode v gs)
  | _ :: _, _, _, .here, ⟨(.ok _, _), _⟩, h => h
  | _ :: _, _, _, .here, ⟨(.error _, _), _⟩, h => h
  | _ :: _, _, _, .there v, ⟨(_, gs), hv⟩, h => sound_globalCode v ⟨gs, hv.2⟩ h

variable {G : List Ty} (D : Defs T G) (gs : GlobalsIn L G t)

def GlobsOk (nm : Nameable) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T)))
    (H : List HandleSite) {G : List Ty}
    (D : Defs T G) (gs : (globalCodes L G).Code) (is : List (AnyVar G)) : Prop :=
  ∀ {u : Ty} (w : Var G u), ⟨u, w⟩ ∈ is →
    (∀ h ∈ D.usesAt handlesC w, HandleOk ds H h) ∧ (∀ x ∈ D.usesAt sendsC w, x.Covered L P H) ∧
    ∀ H' : List HandleSite, (∀ h ∈ H', h ∈ H) → (∀ h ∈ D.usesAt handlesC w, h ∈ H') →
      Sound nm (fun p => CodeOk nm L P ds H' u p.1) (globalAt w gs)

theorem sendAt_prim {Γ ps : List Ty} {r : Ty} {f : Expr T G Γ (.fn ps r)} {args : Exprs T G Γ ps} {w : SendSite}
    (h : sendAt D f args = some w) : sendPrim f = true ∧
      w = ⟨(args.globalCallAt? 0).map fun x => D.usesAt handlesC x.2, args.closeSiteAt? 2⟩ := by
  unfold sendAt at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

theorem globalCall_code {Γ : List Ty} {a : Ty} (σ : CodesIn L Γ t) (n : Expr T G Γ a) {i : AnyVar G}
    (hi : n.globalCall? = some i) (hg : GlobsOk nm L P ds H D gs.val n.globals) (ha : Avail nm.types L T a) :
    SoundG nm (fun o => CodeOk nm L P ds (D.usesAt handlesC i.2) a o.1.val) (encode n gs σ) := by
  unfold ExprAt.globalCall? at hi
  split at hi
  · rename_i v
    cases hi
    have h := hg v (by simp [ExprAt.globals])
    refine call_sound gs σ _ _ (R := fun _ => True) ?_ fun _ => by rw [encodes]; exact soundG_ofG trivial
    rw [encode]
    have hf : SoundG nm (fun o => CodeOk nm L P ds (D.usesAt handlesC v) _ o.1.val) (Build.pure (globalCode v gs)) :=
      sound_globalCode (p := CodeOk nm L P ds (D.usesAt handlesC v) _) v gs (h.2.2 _ (fun x hx => (h.1 x hx).1) fun _ hx => hx)
    exact soundG_mono hf fun _ hf u hu xs _ => hf u hu xs trivial ha
  · cases hi

theorem closeSite_code {Γ : List Ty} {u : Ty} (σ : CodesIn L Γ t) (oa : Expr T G Γ (.dsl .closure [u])) {s : SiteId}
    (hs : oa.closeSite? = some s) : KeepsOk (encode oa gs σ) fun _ o => (show ClosureCode from o.1.val).key.site = s := by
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
    (s : SiteId) (he : x.2.site = s) : x ∈ sitesOf (P.filter (·.source.site == s)) a :=
  mem_sitesOf.2 (List.mem_filter.2 ⟨mem_sitesOf.1 hx, by simpa using he⟩)

theorem encodes_cons_keeps {Γ ts : List Ty} {a : Ty} {e : Expr T G Γ a} {es : Exprs T G Γ ts} {gs : GlobalsIn L G t} {σ : CodesIn L Γ t}
    {p : (coded L a).Code → Prop} {q : (codeds L ts).Code → Prop} (he : KeepsOk (encode e gs σ) fun _ o => p o.1.val)
    (hes : ∀ {u} (h : t.Le u), KeepsOk (encodes es (gs.lift h) (σ.lift h)) fun _ o => q o.1.val) :
    KeepsOk (encodes (.cons e es) gs σ) fun _ o => p o.1.val.1 ∧ q o.1.val.2 := by
  rw [encodes]
  exact bothE_keeps he hes fun _ _ _ _ ha hb _ _ _ h => by cases h; exact ⟨ha _ (.refl _), hb _ (.refl _)⟩

/-- What the codes of a send's arguments say of where they are written: they fit, the name's code names handles that its
global's code names, and the closure's code is the written closure's. -/
def SendArgs (nm : Nameable) (L : Layout) (P : List (AnySite T)) (ds : List (String × ExternalDeclaredV T))
    (H : List HandleSite) (D : Defs T G)
    {Γ : List Ty} {a b c : Ty} (n : Expr T G Γ a) (oa : Expr T G Γ (.dsl .closure [c])) (x : (codeds L [a, b, .dsl .closure [c]]).Code) : Prop :=
  CodesOk nm L P ds H _ x ∧ (∀ k, n.globalCall? = some k → CodeOk nm L P ds (D.usesAt handlesC k.2) a x.1) ∧
    ∀ s, oa.closeSite? = some s → (show ClosureCode from x.2.2.1).key.site = s

theorem sendArgs_code {Γ : List Ty} {a b c : Ty} (σ : CodesIn L Γ t) (n : Expr T G Γ a) (i : Expr T G Γ b)
    (oa : Expr T G Γ (.dsl .closure [c])) (hg : GlobsOk nm L P ds H D gs.val n.globals) (hn : Avail nm.types L T a)
    (h : SoundG nm (fun o => CodesOk nm L P ds H _ o.1.val) (encodes (.cons n (.cons i (.cons oa .nil))) gs σ)) :
    SoundG nm (fun o => SendArgs nm L P ds H D (b := b) n oa o.1.val) (encodes (.cons n (.cons i (.cons oa .nil))) gs σ) :=
  soundG_and h (encodes_cons_keeps (p := fun x => ∀ k, n.globalCall? = some k → CodeOk nm L P ds (D.usesAt handlesC k.2) a x)
    (q := fun x : (codeds L [b, .dsl .closure [c]]).Code => ∀ s, oa.closeSite? = some s → (show ClosureCode from x.2.1).key.site = s)
    (fun X hX o ho _ hk => (globalCall_code D gs σ n hk hg hn).keeps X hX o ho) fun _ =>
    (encodes_cons_keeps (p := fun _ => True)
      (q := fun x : (codeds L [.dsl .closure [c]]).Code => ∀ s, oa.closeSite? = some s → (show ClosureCode from x.1).key.site = s)
      .trivial fun _ => (encodes_cons_keeps (q := fun _ => True)
        (p := fun x : (coded L (.dsl .closure [c])).Code => ∀ s, oa.closeSite? = some s → (show ClosureCode from x).key.site = s)
        (fun X hX o ho _ hs => closeSite_code _ _ oa hs X hX o ho) fun _ => .trivial).mono fun _ _ _ h => h.1).mono fun _ _ _ h => h.2)

/-- The site a send's closure is of is among those the send can name. -/
theorem closureOk_sitesIn {a : Ty} {c : ClosureCode} (ho : ClosureOk P a c) {hs : Option (List HandleSite)} {site : Option SiteId}
    (h : ∀ s, site = some s → c.key.site = s) : ClosureOk (SendSite.sitesIn ⟨hs, site⟩ P) a c := by
  obtain ⟨s, hs', hsite, hΓ⟩ := ho
  refine ⟨s, ?_, hsite, hΓ⟩
  cases site with
  | none => simpa [SendSite.sitesIn] using hs'
  | some sid => simp only [SendSite.sitesIn]; exact sitesOf_filter hs' sid (hsite.trans (h sid rfl))

theorem sendCall_sound (hC : Covers nm.types L P ds) {Γ ps : List Ty} {r : Ty} (σ : CodesIn L Γ t)
    (f : Expr T G Γ (.fn ps r))
    (args : Exprs T G Γ ps) (hf : f.Placed nm.written) {w : SendSite} (hsa : sendAt D f args = some w)
    (hw : w.Covered L P H)
    (hg : GlobsOk nm L P ds H D gs.val args.globals) (htys : ∀ u ∈ ExprsAt.tys args, Avail nm.types L T u)
    (hargs : ∀ {u} (h : t.Le u), SoundG nm (fun o => CodesOk nm L P ds H ps o.1.val) (encodes args (gs.lift h) (σ.lift h)))
    (hr : Avail nm.types L T r) : SoundG nm (fun o => CodeOk nm L P ds H r o.1.val) (encode (.call f args) gs σ) := by
  have hL := hC.sorted
  obtain ⟨hsp, rfl⟩ := sendAt_prim D hsa
  unfold sendPrim at hsp
  split at hsp
  · rename_i p ts hp pl
    cases p <;> simp only [Prim.sends, Bool.false_eq_true] at hsp
    case requestCommand =>
      rcases args with _ | ⟨n, _ | ⟨i, _ | ⟨oa, _ | ⟨_, _⟩⟩⟩⟩
      simp only [ExprsAt.globalCallAt?, ExprsAt.closeSiteAt?] at hw
      refine call_sound (R := SendArgs nm L P ds H D n oa) gs σ _ _ (soundG_mono (prim_placed gs σ hf rfl) fun o ho => ?_) fun h =>
        sendArgs_code D _ _ n i oa (fun w hw => hg w (List.mem_append_left _ hw)) (htys _ (List.mem_append_left _ (ExprAt.tys_head n))) (hargs h)
      obtain ⟨⟨f, hv⟩, c⟩ := o; cases ho
      rintro u hu xs ⟨hx, hqn, hqo⟩
      refine soundG_placed hf (requestCommand_sound hC pl.lit hp hw rfl _ hx
        (htys _ (by simp [ExprsAt.tys, ExprAt.tys_head])).within ?_
        (closureOk_sitesIn hx.2.2.1 hqo) hr)
      cases hgc : n.globalCall? with
      | none => simp only [SendSite.handlesIn, Option.map_none]; exact hx.1
      | some k => simp only [SendSite.handlesIn, Option.map_some]; exact hqn k hgc
    case requestQuery =>
      rcases args with _ | ⟨n, _ | ⟨i, _ | ⟨oa, _ | ⟨_, _⟩⟩⟩⟩
      simp only [ExprsAt.globalCallAt?, ExprsAt.closeSiteAt?] at hw
      refine call_sound (R := SendArgs nm L P ds H D n oa) gs σ _ _ (soundG_mono (prim_placed gs σ hf rfl) fun o ho => ?_) fun h =>
        sendArgs_code D _ _ n i oa (fun w hw => hg w (List.mem_append_left _ hw)) (htys _ (List.mem_append_left _ (ExprAt.tys_head n))) (hargs h)
      obtain ⟨⟨f, hv⟩, c⟩ := o; cases ho
      rintro u hu xs ⟨hx, hqn, hqo⟩
      refine soundG_placed hf (requestQuery_sound hC pl.lit hp hw rfl _ hx
        (htys _ (by simp [ExprsAt.tys, ExprAt.tys_head])).within ?_
        (closureOk_sitesIn hx.2.2.1 hqo) hr)
      cases hgc : n.globalCall? with
      | none => simp only [SendSite.handlesIn, Option.map_none]; exact hx.1
      | some k => simp only [SendSite.handlesIn, Option.map_some]; exact hqn k hgc
  · cases hsp

structure NodesOk (nm : Nameable) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T)))
    (H : List HandleSite)
    {G : List Ty} (D : Defs T G) (gs : (globalCodes L G).Code) (c : {α : Type} → Visit T G α → List α) : Prop where
  tys : ∀ u ∈ c tysV, Avail nm.types L T u
  sites : ∀ s ∈ c (sitesV D), s ∈ P
  handles : ∀ h ∈ c handlesV, HandleOk ds H h
  sends : ∀ x ∈ c (sendsV D), x.Covered L P H
  globs : GlobsOk nm L P ds H D gs (c globalsV)

theorem NodesOk.mono {D : Defs T G} {gs : (globalCodes L G).Code} {c c' : {α : Type} → Visit T G α → List α}
    (h : NodesOk nm L P ds H D gs c) (hs : ∀ {α : Type} (v : Visit T G α), ∀ x ∈ c' v, x ∈ c v) :
    NodesOk nm L P ds H D gs c' :=
  ⟨fun u hu => h.tys u (hs _ u hu), fun x hx => h.sites x (hs _ x hx), fun x hx => h.handles x (hs _ x hx),
    fun x hx => h.sends x (hs _ x hx), fun w hw => h.globs w (hs _ _ hw)⟩

theorem NodesOk.own {Γ : List Ty} {t : Ty} {e : Expr T G Γ t} {gs : (globalCodes L G).Code}
    (h : NodesOk nm L P ds H D gs (ExprAt.collect · e)) :
    Avail nm.types L T t :=
  h.tys t (ExprAt.tys_eq_collect e ▸ ExprAt.tys_head e)

mutual
theorem encode_sound (hC : Covers nm.types L P ds) : {Γ : List Ty} → {a : Ty} → {t : TermTable} → (e : Expr T G Γ a) →
    (gs : GlobalsIn L G t) →
    (σ : CodesIn L Γ t) → CodesOk nm L P ds H Γ σ.val → NodesOk nm L P ds H D gs.val
    (ExprAt.collect · e) → e.Placed nm.written →
    SoundG nm (fun o => CodeOk nm L P ds H a o.1.val) (encode e gs σ)
  | _, _, _, .int _, _, _, _, _, _ => by rw [encode]; exact soundG_ofG avail_int
  | _, _, _, .str s, _, _, _, _, _ => by rw [encode]; exact soundG_ofG avail_str
  | _, _, _, .bool _, _, _, _, _, _ => by rw [encode]; exact soundG_ofG avail_bool
  | _, _, _, .var v, _, σ, hσ, _, _ => by rw [encode]; exact soundG_ofG (codeOk_var v σ hσ)
  | _, a, _, .global v, gs, _, _, hU, _ => by
    have h := hU.globs v (by simp)
    rw [encode]
    exact sound_globalCode (p := CodeOk nm L P ds H a) v gs (h.2.2 H (fun _ hx => hx) fun x hx => (h.1 x hx).1)
  | _, _, _, .ctor v es _, gs, σ, hσ, hU, h0 => by
    rw [encode]
    exact soundG_placed h0.1 (soundG_bind (encodes_sound hC es gs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2) fun _ _ _ =>
      soundG_needs ⟨Ty.within_tuple.2 (TypeDecl.altsAt_within hU.own.within _ (List.get_mem _ _)), nofun⟩ fun _ =>
        soundG_bind (variant_sound hC.sorted hU.own has_adt) fun _ _ _ => soundG_pure (codeOk_term rfl hU.own _))
  | _, _, _, .field _ _ _ e _, gs, σ, hσ, hU, h0 => by
    rw [encode]
    exact soundG_placed h0.1 (soundG_bind (encode_sound hC e gs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2) fun _ _ hx =>
      soundG_look (foundOf_sound hC.sorted hx has_adt) fun _ _ _ => soundG_build fun _ _ =>
        soundG_needs ⟨hU.own.within, nofun⟩ fun hc => soundG_pure (codeOk_term hc hU.own _))
  | _, _, _, .index e k _, gs, σ, hσ, hU, h0 => by
    rw [encode]
    exact soundG_placed h0.1 (soundG_bind (encode_sound hC e gs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2) fun _ _ hx =>
      soundG_look (foundOf_sound hC.sorted hx has_tuple) fun _ _ _ => soundG_build fun _ _ =>
        soundG_needs ⟨hU.own.within, nofun⟩ fun hc => soundG_pure (codeOk_term hc hU.own _))
  | _, _, _, .update _ e p _, gs, σ, hσ, hU, h0 => by
    rw [encode]
    exact soundG_placed h0.1 (soundG_bind (encode_sound hC e gs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2.1) fun h x hx =>
      soundG_look (foundOf_sound hC.sorted hx has_adt) fun F _ _ =>
        have hp := encodePatch_sound hC p (gs.lift h) (σ.lift h) hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2.2
          F.d (F.viewT (x.1.term rfl) rfl) 0
        soundG_bind hp fun _ _ _ => soundG_ofG (codeOk_term rfl hU.own _))
  | _, r, t, .call f args, gs, σ, hσ, hU, h0 => by
    have hargs := fun {u} (h : t.Le u) => encodes_sound hC args (gs.lift h) (σ.lift h) hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2
    cases hha : handleAt f args with
    | some h => exact handleCall_sound gs σ f args h0.1 hha (hU.handles h (by simp [hha])) hargs
    | none =>
      cases hsa : sendAt D f args with
      | some w =>
        exact sendCall_sound D gs hC σ f args h0.1 hsa (hU.sends w (by simp [hsa]))
          (fun w hw => hU.globs w (by simp [← ExprsAt.globals_eq_collect, hw]))
          (fun u hu => hU.tys u (by simp [← ExprsAt.tys_eq_collect, hu])) hargs
          (hU.tys r (by simp))
      | none =>
        exact call_sound gs σ f args (soundG_mono (encode_sound hC f gs σ hσ ⟨fun u hu => hU.tys u (by simp [hu]),
          fun s h => hU.sites s (by simp [h]), fun h hm => hU.handles h (by simp [hha, hm]),
          fun x hx => hU.sends x (by simp [sendPrim_of_sendAt hsa, hx]), fun w hw => hU.globs w (by simp [hw])⟩ h0.1)
          fun _ hf u hu xs hxs => hf u hu xs hxs (hU.tys r (by simp))) hargs
  | _, _, _, .lam body, gs, σ, hσ, hU, h0 => by
    rw [encode]
    exact soundG_ofG fun _ hu xs hxs _ => encode_sound hC body (gs.lift hu) _ (codesOk_append xs (σ.lift hu) hxs hσ)
      (hU.mono fun _ _ hx => by simp [hx]) h0
  | _, _, _, .let_ e body, gs, σ, hσ, hU, h0 => by
    rw [encode]
    exact soundG_bind (encode_sound hC e gs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0.1) fun _ _ hx =>
      soundG_bind (encode_sound hC body _ _ ⟨hx, hσ⟩ (hU.mono fun _ _ hx => by simp [hx]) h0.2) fun _ _ hr => soundG_ofG hr
  | _, _, _, .case e cs _ _, gs, σ, hσ, hU, h0 => by
    rw [encode]
    exact soundG_placed h0.1 (soundG_bind (encode_sound hC e gs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2.1) fun h _ hx =>
      have hcs := encodeClauses_sound hC cs (gs.lift h) (σ.lift h) hσ _ hx (hU.mono fun _ _ hx => by simp [hx]) h0.2.2
      soundG_bind hcs fun _ _ hr => soundG_ofG (hr _ (Option.some_get _).symm))
  | _, _, _, .list items _, gs, σ, hσ, hU, h0 => by
    rw [encode]
    exact soundG_placed h0.1 (soundG_bind (encodeItems_sound hC items gs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2) fun _ _ _ =>
      soundG_needs ⟨(by simpa using hU.own.within : Ty.within nm.types _ = true), nofun⟩ fun _ =>
        soundG_bind (listOf_sound hC.sorted _ hU.own) fun _ _ _ =>
        soundG_ofG (codeOk_term rfl hU.own _))
  | _, _, _, .tuple es _, gs, σ, hσ, hU, h0 => by
    rw [encode]
    exact soundG_placed h0.1 (soundG_bind (encodes_sound hC es gs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2) fun _ _ _ =>
      soundG_needs ⟨hU.own.within, nofun⟩ fun _ => soundG_bind (variant_sound hC.sorted hU.own has_tuple) fun _ _ _ =>
        soundG_pure (codeOk_term rfl hU.own _))
  | _, _, _, .bin op l r _, gs, σ, hσ, hU, h0 => by
    rw [encode]
    have hl : NodesOk nm L P ds H D gs.val (ExprAt.collect · l) := hU.mono fun _ _ hx => by simp [hx]
    exact soundG_placed h0.1 (soundG_both (encode_sound hC l gs σ hσ hl h0.2.1)
      (fun h => encode_sound hC r (gs.lift h) (σ.lift h) hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2.2) fun _ x h2 _ hx _ =>
      soundG_bind (encodeBin_sound hC.sorted op (x.1.up h2) _ hx hl.own.within hU.own) fun _ _ hr => soundG_ofG hr)
  | _, _, _, .not e, gs, σ, hσ, hU, h0 => by
    rw [encode]
    exact soundG_bind (encode_sound hC e gs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0) fun _ _ _ => soundG_ofG avail_bool
  | _, _, _, .neg e, gs, σ, hσ, hU, h0 => by
    rw [encode]
    exact soundG_bind (encode_sound hC e gs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0) fun _ _ _ => soundG_ofG avail_int
  | _, _, _, .prim p args hp pl, _, _, _, hU, hp' => by
    rw [encode]
    exact soundG_placed hp' (soundG_look (primCode_sound hC p pl.lit args hp (fun x hx => hU.handles x (by simp_all))
      (fun hp' => hU.sends _ (by simp [hp'])) hU.own.within) fun _ _ hc => soundG_ofG (codeOk_placed hp' hc))
  | _, _, _, @ExprAt.close _ _ _ _ _ Γ' t' site env hΓ' hF ht' body, gs, σ, hσ, hU, h0 => by
    rw [encode]
    exact soundG_placed h0.1 (soundG_bind (encodes_sound hC env gs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2.1) fun _ _ _ =>
      soundG_needs ⟨Ty.within_tuple.2 fun u hu => (hU.tys u (by
        simp [← ExprsAt.tys_eq_collect, ExprsAt.mem_tys env u hu])).within, nofun⟩
        fun _ => soundG_pure ⟨⟨_, ⟨⟨site, G, D, hΓ', hF, body⟩, ht'⟩⟩, mem_sitesOf.2 (hU.sites _ (by simp)), rfl, rfl⟩)
  | _, _, _, .closeRequest .., _, _, _, _, h0 => by
    rw [encode]; exact soundG_gap ⟨rfl, fun _ h => Option.some.inj h ▸ h0.1⟩
theorem encodes_sound (hC : Covers nm.types L P ds) : {Γ : List Ty} → {ts : List Ty} → {t : TermTable} →
    (es : Exprs T G Γ ts) →
    (gs : GlobalsIn L G t) → (σ : CodesIn L Γ t) → CodesOk nm L P ds H Γ σ.val → NodesOk nm L P ds H D gs.val
    (ExprsAt.collect · es) → es.Placed nm.written →
    SoundG nm (fun o => CodesOk nm L P ds H ts o.1.val) (encodes es gs σ)
  | _, _, _, .nil, _, _, _, _, _ => by rw [encodes]; exact soundG_ofG trivial
  | _, _, _, .cons e es, gs, σ, hσ, hU, h0 => by
    rw [encodes]
    exact soundG_both (encode_sound hC e gs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0.1)
      (fun h => encodes_sound hC es (gs.lift h) (σ.lift h) hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2)
      fun _ _ _ _ h h' => soundG_ofG ⟨h, h'⟩
theorem encodeItems_sound (hC : Covers nm.types L P ds) : {Γ : List Ty} → {a : Ty} → {t : TermTable} →
    (es : Items T G Γ a) →
    (gs : GlobalsIn L G t) → (σ : CodesIn L Γ t) → CodesOk nm L P ds H Γ σ.val → NodesOk nm L P ds H D gs.val
    (ItemsAt.collect · es) → es.Placed nm.written →
    GapsOk nm (encodeItems es gs σ)
  | _, _, _, .nil, _, _, _, _, _ => by rw [encodeItems]; exact soundG_ofG trivial
  | _, _, _, .cons e es, gs, σ, hσ, hU, h0 => by
    rw [encodeItems]
    exact soundG_both (encode_sound hC e gs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0.1)
      (fun h => encodeItems_sound hC es (gs.lift h) (σ.lift h) hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2)
      fun _ _ _ _ _ _ => soundG_ofG trivial
theorem encodePatch_sound (hC : Covers nm.types L P ds) : {Γ : List Ty} → {ts : List Ty} → {t : TermTable} →
    (p : Patch T G Γ ts) →
    (gs : GlobalsIn L G t) → (σ : CodesIn L Γ t) → CodesOk nm L P ds H Γ σ.val → NodesOk nm L P ds H D gs.val
    (PatchAt.collect · p) → p.Placed nm.written →
    (d : Nat) → (x : TmIn t (.dt d)) → (j : Nat) → GapsOk nm (encodePatch p gs σ d x j)
  | _, _, _, .nil, _, _, _, _, _, _, _, _ => by rw [encodePatch]; exact soundG_ofG trivial
  | _, _, _, .keep rest, gs, σ, hσ, hU, h0, d, x, j => by
    rw [encodePatch]
    exact soundG_bind (encodePatch_sound hC rest gs σ hσ (hU.mono fun _ _ hx => by simp [hx]) h0 d x _) fun _ _ _ => soundG_ofG trivial
  | _, _, _, .set e rest, gs, σ, hσ, hU, h0, d, x, j => by
    rw [encodePatch]
    have he : NodesOk nm L P ds H D gs.val (ExprAt.collect · e) := hU.mono fun _ _ hx => by simp [hx]
    exact soundG_both (p := fun _ => True) (q := fun _ => True)
      (soundG_bind (encode_sound hC e gs σ hσ he h0.1) fun _ _ _ => soundG_termOf he.own.within fun _ => soundG_pure trivial)
      (fun h => encodePatch_sound hC rest (gs.lift h) (σ.lift h) hσ (hU.mono fun _ _ hx => by simp [hx]) h0.2 d (x.lift h) _)
      fun _ _ _ _ _ _ => soundG_ofG trivial
theorem encodeClauses_sound (hC : Covers nm.types L P ds) : {Γ : List Ty} → {a r : Ty} → {sh : List Shape} →
    {ne : Bool} → {t : TermTable} →
    (cs : Clauses T G Γ a r sh ne) → (gs : GlobalsIn L G t) → (σ : CodesIn L Γ t) → CodesOk nm L P ds H Γ σ.val →
    (s : CodeIn L a t) →
    CodeOk nm L P ds H a s.val → NodesOk nm L P ds H D gs.val (ClausesAt.collect · cs) → cs.Placed nm.written →
    SoundG nm (fun o => ∀ p, o.val = some p → CodeOk nm L P ds H r p.1.val) (encodeClauses cs gs σ s)
  | _, _, _, _, _, _, .nil, _, _, _, _, _, _, _ => by rw [encodeClauses]; exact soundG_pure fun _ h => nomatch h
  | _, _, r, _, _, _, .cons p body rest, gs, σ, hσ, s, hs, hU, h0 => by
    rw [encodeClauses]
    have hbd : NodesOk nm L P ds H D gs.val (ExprAt.collect · body) := hU.mono fun _ _ hx => by simp [hx]
    refine soundG_both (p := fun x => CodeOk nm L P ds H r x.2.1.val) (soundG_bind (encodePat_sound hC.sorted p s hs) fun h m hδ =>
        soundG_bind (encode_sound hC body (gs.lift h) _ (codesOk_append _ (σ.lift h) hδ hσ) hbd h0.1) fun _ _ hb => soundG_pure hb)
      (fun h => encodeClauses_sound hC rest (gs.lift h) (σ.lift h) hσ (s.up h) hs (hU.mono fun _ _ hx => by simp [hx]) h0.2)
      fun _ (m, b) _ o hb _ => ?_
    match o with
    | ⟨none, _⟩ => exact soundG_pure fun p hp => by cases hp; exact hb
    | ⟨some o, _⟩ => exact soundG_needs ⟨hbd.own.within, nofun⟩ fun hr => soundG_ofG fun p _ => codeOk_term hr hbd.own _
  | _, _, r, _, _, _, .guarded p g body rest, gs, σ, hσ, s, hs, hU, h0 => by
    rw [encodeClauses]
    have hbd : NodesOk nm L P ds H D gs.val (ExprAt.collect · body) := hU.mono fun _ _ hx => by simp [hx]
    refine soundG_both (p := fun x => CodeOk nm L P ds H r x.2.2.1.val) (soundG_bind (encodePat_sound hC.sorted p s hs) fun h m hδ =>
        have hσ' := codesOk_append _ (σ.lift h) hδ hσ
        soundG_both (encode_sound hC g (gs.lift h) _ hσ' (hU.mono fun _ _ hx => by simp [hx]) h0.1)
          (fun h' => encode_sound hC body (gs.lift (by le_chain)) _ hσ' hbd h0.2.1) fun _ _ _ _ _ hb => soundG_pure hb)
      (fun h => encodeClauses_sound hC rest (gs.lift h) (σ.lift h) hσ (s.up h) hs (hU.mono fun _ _ hx => by simp [hx]) h0.2.2)
      fun _ (m, g, b) _ o hb _ => ?_
    match o with
    | ⟨none, _⟩ => exact soundG_ofG fun p hp => by cases hp; exact hb
    | ⟨some o, _⟩ => exact soundG_needs ⟨hbd.own.within, nofun⟩ fun hr => soundG_ofG fun p _ => codeOk_term hr hbd.own _
end

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite}

theorem sound_map_code {a : Ty} {t : TermTable} {x : Except EncodeGaps (CondIn L a t)} {p : (coded L a).Code → Prop}
    (h : Sound nm (fun o => p o.1.val) x) : Sound nm (fun o => p o.1) (x.map fun o => (o.1.val, o.2.tm)) := by
  cases x <;> exact h

theorem Defs.encode_sound (hC : Covers nm.types L P ds) : {G : List Ty} → (defs : Defs T G) → defs.Placed nm.written →
    {t : Ty} → {K : List HandleSite} →
    (v : Var G t) → (∀ u ∈ defs.usesAt tysC v, Avail nm.types L T u) → (∀ s ∈ defs.usesAt sitesC v, s ∈ P) →
    (∀ h ∈ defs.usesAt handlesC v, HandleOk ds K h) → (∀ x ∈ defs.usesAt sendsC v, x.Covered L P K) → {X : TermTable} →
    Sound nm (fun p => CodeOk nm L P ds K t p.1) (globalAt v (defs.encode L (t := X)).val.1.val)
  | _ :: _, .snoc defs u0 body, hp, _, _, .here, ht, hs, hh, hw, _ => by
    simp only [Defs.usesAt, Defs.uses, Var.entry_here, ExprAt.usesWith, tysC, sitesC, handlesC, sendsC,
      ExprAt.tys_eq_collect, ExprAt.sites_eq_collect, ExprAt.handles_eq_collect, ExprAt.sends_eq_collect,
      ExprAt.globals_eq_collect] at ht hs hh hw
    refine sound_map_code (Tazuna.Smt.encode_sound defs hC body (defs.encode L).val.1 .nil trivial
      ⟨fun u hu => ht u (List.mem_append_left _ hu),
      fun s h => hs s (List.mem_append_left _ h), fun h hm => hh h (List.mem_append_left _ hm),
      fun x hx => hw x (List.mem_append_left _ hx),
      fun w hi => ⟨fun h hm => hh h (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, hm⟩)),
        fun x hx => hw x (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, hx⟩)),
        fun _ hsub hin => Defs.encode_sound hC defs hp.1 w
          (fun u h => ht u (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, h⟩)))
          (fun s h => hs s (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, h⟩)))
          (fun h hm => ⟨hin h hm, (hh h (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, hm⟩))).2⟩)
          (fun x hx => SendSite.Covered.mono (hw x (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, hx⟩)))
            (fun _ h => h) hsub)⟩⟩ hp.2)
  | _ :: _, .snoc defs _ _, hp, _, _, .there v, ht, hs, hh, hw, _ => by
    simp only [Defs.usesAt, Defs.uses, Var.entry_there] at ht hs hh hw
    exact Defs.encode_sound hC defs hp.1 v ht hs hh hw

def UsesOk (nm : Nameable) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T)))
    (H : List HandleSite) {G Γ : List Ty}
    {t : Ty} (D : Defs T G) (e : Expr T G Γ t) : Prop :=
  (∀ u ∈ e.uses tysC D, Avail nm.types L T u) ∧ (∀ x ∈ e.uses sitesC D, x ∈ P) ∧ (∀ h ∈ e.uses handlesC D, HandleOk ds H h)

theorem globs_of_uses (hC : Covers nm.types L P ds) {G Γ : List Ty} {t : Ty} {D : Defs T G} (hD : D.Placed nm.written)
    {e : Expr T G Γ t}
    (hu : UsesOk nm L P ds H D e) (hw : ∀ x ∈ e.uses sendsC D, x.Covered L P H) {t : TermTable} :
    GlobsOk nm L P ds H D (D.encode L (t := t)).val.1.val e.globals :=
  fun w hi => ⟨fun h hm => hu.2.2 h (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, hm⟩)),
    fun x hx => hw x (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, hx⟩)),
    fun _ hsub hin => Defs.encode_sound hC D hD w
      (fun u h => hu.1 u (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, h⟩)))
      (fun s h => hu.2.1 s (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, h⟩)))
      (fun h hm => ⟨hin h hm, (hu.2.2 h (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, hm⟩))).2⟩)
      (fun x hx => SendSite.Covered.mono (hw x (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, hx⟩)))
        (fun _ h => h) hsub)⟩

end

end Tazuna.Smt
