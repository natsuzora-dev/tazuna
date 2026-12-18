import Tazuna.Smt.CheckedState
import Tazuna.Ir.TyWithin

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

variable {tb : Nat}

def EncodeGap.isLayout : EncodeGap → Bool
  | .layout _ => true
  | _ => false

def _root_.Tazuna.Smt.Unencodable.within (n : Nat) : Unencodable → Bool
  | .function t | .equality t | .unsortable t | .slots t => t.within n
  | .builtin _ | .requestClosure => true

def EncodeGap.within (n : Nat) : EncodeGap → Bool
  | .unencodable l _ => l.within n
  | .layout _ => true

/-- Each gap is of a construct with no terms (no layout gap), whose types are within `tb`, so a line can name it. -/
def EncodeGaps.Reportable (tb : Nat) (g : EncodeGaps) : Prop :=
  ∀ r ∈ g.toList, r.isLayout = false ∧ r.within tb = true

theorem reportable_one {r : EncodeGap} (h : r.isLayout = false ∧ r.within tb = true) : (r : EncodeGaps).Reportable tb := by
  intro r' hr; simp only [EncodeGaps.toList, List.mem_singleton] at hr; subst hr; exact h

/-- The encoding has terms where `p` holds of them, or each gap it meets is reportable. -/
def Sound (tb : Nat) {α : Type} (p : α → Prop) : Except EncodeGaps α → Prop
  | .ok a => p a
  | .error r => r.Reportable tb

section
variable {α β : Type} {p : α → Prop} {q : β → Prop}

theorem sound_bind {x : Except EncodeGaps α} {f : α → Except EncodeGaps β} (hx : Sound tb p x) (hf : ∀ a, p a → Sound tb q (f a)) :
    Sound tb q (x >>= f) := by
  cases x with
  | error r => exact hx
  | ok a => exact hf a hx

/-- A definition's error is its gaps. -/
theorem errorsOf_single {x : Except EncodeGaps α} (h : Sound tb p x) :
    ∀ r ∈ errorsOf (single x), r.Reportable tb := by
  intro r hr
  cases x with
  | ok _ => cases hr
  | error r' => simp only [single, Except.mapError, errorsOf, List.mem_singleton] at hr; subst hr; exact h

theorem errorsOf_defined {x : Except EncodeGaps α} (h : Sound tb p x) :
    ∀ r ∈ errorsOf (Defined.of x), r.Reportable tb := by
  intro r hr
  cases x with
  | ok _ => cases hr
  | error r' => simp only [Defined.of, errorsOf, List.mem_singleton] at hr; subst hr; exact h

theorem sound_map {x : Except EncodeGaps α} {f : α → β} (hx : Sound tb p x) : Sound tb (fun _ => True) (f <$> x) := by
  cases x with
  | error r => exact hx
  | ok a => trivial

theorem sound_bothE {x : Except EncodeGaps α} {y : Except EncodeGaps β} (hx : Sound tb p x) (hy : Sound tb q y) :
    Sound tb (fun ab => p ab.1 ∧ q ab.2) (bothE x y) := by
  cases x with
  | ok a => cases y with
    | ok b => exact ⟨hx, hy⟩
    | error e => exact hy
  | error e1 => cases y with
    | ok b => exact hx
    | error e2 =>
      intro r hr
      have hr' : r = e1.first ∨ r ∈ e1.rest ∨ r ∈ e2.toList := by
        simpa only [EncodeGaps.toList, List.mem_cons, List.mem_append] using hr
      rcases hr' with rfl | hr | hr
      · exact hx _ (List.mem_cons_self ..)
      · exact hx _ (List.mem_cons_of_mem _ hr)
      · exact hy _ hr

theorem sound_bind_ok {x : Except EncodeGaps α} {f : α → Except EncodeGaps β} {a : α} (hx : x = .ok a) (hf : Sound tb q (f a)) :
    Sound tb q (x >>= f) := by
  subst hx; exact hf

theorem sound_mono {x : Except EncodeGaps α} {p' : α → Prop} (hx : Sound tb p x) (h : ∀ a, p a → p' a) : Sound tb p' x := by
  cases x with
  | error r => exact hx
  | ok a => exact h a hx

theorem sound_placed {x : Except EncodeGaps α} {pl : SpecPlace} (hx : Sound tb p x) : Sound tb p (placed pl x) := by
  cases x with
  | ok a => exact hx
  | error g =>
    intro r hr
    simp only [EncodeGaps.at, EncodeGaps.toList, List.mem_cons, List.mem_map] at hr
    have key : ∀ r', r' ∈ g.toList → (r'.at pl).isLayout = false ∧ (r'.at pl).within tb = true := fun r' hr' => by
      have h := hx r' hr'
      cases r' with
      | unencodable l o => cases o <;> exact h
      | layout _ => exact h
    rcases hr with rfl | ⟨r', hr', rfl⟩
    · exact key _ (List.mem_cons_self ..)
    · exact key _ (List.mem_cons_of_mem _ hr')

theorem sound_need {r : EncodeGap} {o : Option α} (h : o = none → r.isLayout = false) (hw : r.within tb = true) :
    Sound tb (fun a => o = some a) (need r o) := by
  cases o with
  | none => exact reportable_one ⟨h rfl, hw⟩
  | some a => rfl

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

theorem lacks_gap {t : Ty} (h : (lacks T t).isLayout = true) : t.sorted T = true := by
  unfold lacks at h; split at h
  · assumption
  · cases h

theorem within_lacks {t : Ty} (h : t.within tb = true) : (lacks T t).within tb = true := by
  unfold lacks; split <;> simp [EncodeGap.within, Unencodable.within, h]

theorem sound_lacks {α : Type} {t : Ty} {o : Option α} (ha : Avail tb L T t) (hf : L.Has T t → o.isSome = true) :
    Sound tb (fun a => o = some a) (need (lacks T t) o) :=
  sound_need (fun ho => by
    cases hg : (lacks T t).isLayout with
    | false => rfl
    | true => have := hf (ha (lacks_gap hg)); simp [ho] at this) (within_lacks ha.within)

theorem has_of_find (hL : SortedLayout L T) {t : Ty} (ha : Avail tb L T t) {x : Nat × Nat} (h : L.find? t = some x) : L.Has T t :=
  ha (sorted_of_find hL h)

end

section
variable (tb : Nat) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite)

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
  | k, a, _ => Avail tb L T (.dsl k a)

mutual
def CodeOk : (t : Ty) → Code L t → Prop
  | .fn ps r, f => ∀ xs, CodesOk ps xs → Avail tb L T r → Sound tb (fun p => CodeOk r p.1) (f xs)
  | .dsl k a, c => DslOk tb L P ds H k a c
  | .int, _ => Avail tb L T .int
  | .span, _ => Avail tb L T .span
  | .bool, _ => Avail tb L T .bool
  | .str, _ => Avail tb L T .str
  | .point u, _ => Avail tb L T (.point u)
  | .id, _ => Avail tb L T .id
  | .param i, _ => Avail tb L T (.param i)
  | .list t, _ => Avail tb L T (.list t)
  | .bag t, _ => Avail tb L T (.bag t)
  | .tuple ts, _ => Avail tb L T (.tuple ts)
  | .adt i a, _ => Avail tb L T (.adt i a)
  | .table k v, _ => Avail tb L T (.table k v)
def CodesOk : (ts : List Ty) → Codes L ts → Prop
  | [], () => True
  | t :: ts, (c, cs) => CodeOk t c ∧ CodesOk ts cs
end

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite}

theorem codeOk_placed {pl : SpecPlace} : {t : Ty} → {c : Code L t} → CodeOk tb L P ds H t c →
    CodeOk tb L P ds H t (Code.placed pl t c)
  | .fn _ _, _, h => fun xs hxs ha => sound_placed (h xs hxs ha)
  | .dsl _ _, _, h | .list _, _, h | .int, _, h | .str, _, h | .tuple _, _, h | .adt .., _, h
  | .param _, _, h | .bag _, _, h | .table .., _, h | .point _, _, h | .id, _, h | .span, _, h | .bool, _, h => h

theorem codeOk_ofSorted? : {t : Ty} → {x : Term (L.sort t)} → {c : Code L t} → Code.ofSorted? t x = some c → Avail tb L T t →
    CodeOk tb L P ds H t c
  | .fn .., _, _, h, _ => by simp [Code.ofSorted?] at h
  | .dsl k a, _, _, h, ha => by cases k <;> simp_all [Code.ofSorted?, Dsl.coding, DslCoding.ofSorted?, CodeOk, DslOk]
  | .int, _, _, _, ha | .str, _, _, _, ha | .point _, _, _, _, ha | .id, _, _, _, ha | .param _, _, _, _, ha
  | .list _, _, _, _, ha | .bag _, _, _, _, ha | .tuple _, _, _, _, ha | .adt .., _, _, _, ha | .table .., _, _, _, ha | .span, _, _, _, ha | .bool, _, _, _, ha => ha

theorem avail_of_sorted? : {t : Ty} → {c : Code L t} → {x : Term (L.sort t)} → Code.sorted? t c = some x →
    CodeOk tb L P ds H t c → Avail tb L T t
  | .fn .., _, _, h, _ => by simp [Code.sorted?] at h
  | .dsl k a, _, _, h, ha => by cases k <;> simp_all [Code.sorted?, Dsl.coding, DslCoding.sorted?, CodeOk, DslOk]
  | .int, _, _, _, ha | .str, _, _, _, ha | .point _, _, _, _, ha | .id, _, _, _, ha | .param _, _, _, _, ha
  | .list _, _, _, _, ha | .bag _, _, _, _, ha | .tuple _, _, _, _, ha | .adt .., _, _, _, ha | .table .., _, _, _, ha | .span, _, _, _, ha | .bool, _, _, _, ha => ha

theorem codesOk_ofItems : {ts : List Ty} → {xs : SlotItems (ts.map L.sort)} → {cs : Codes L ts} →
    Codes.ofItems? ts xs = some cs → (∀ t ∈ ts, Avail tb L T t) → CodesOk tb L P ds H ts cs
  | [], (), (), _, _ => trivial
  | t :: ts, (x, xs), (c, cs), h, ha => by
    simp only [Codes.ofItems?, Option.bind_eq_bind, Option.pure_def] at h
    cases hc : Code.ofSorted? t x with
    | none => simp [hc] at h
    | some c' =>
      cases hcs : Codes.ofItems? (L := L) ts xs with
      | none => simp [hc, hcs] at h
      | some cs' =>
        simp only [hc, hcs, Option.bind_some] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨codeOk_ofSorted? hc (ha t (by simp)), codesOk_ofItems hcs fun u hu => ha u (by simp [hu])⟩

theorem codeOk_share : (t : Ty) → (c : Code L t) → CodeOk tb L P ds H t c → CodeOk tb L P ds H t (Code.share t c)
  | .fn .., _, h => h
  | .dsl k a, _, h => by cases k <;> exact h
  | .int, _, h | .str, _, h | .point _, _, h | .id, _, h | .param _, _, h
  | .list _, _, h | .bag _, _, h | .tuple _, _, h | .adt .., _, h | .table .., _, h | .span, _, h | .bool, _, h => h

theorem codesOk_share : (ts : List Ty) → (cs : Codes L ts) → CodesOk tb L P ds H ts cs →
    CodesOk tb L P ds H ts (Codes.share ts cs)
  | [], (), _ => trivial
  | t :: ts, (c, cs), ⟨h, hs⟩ => ⟨codeOk_share t c h, codesOk_share ts cs hs⟩

theorem codesOk_append : {a b : List Ty} → (xs : Codes L a) → (ys : Codes L b) → CodesOk tb L P ds H a xs →
    CodesOk tb L P ds H b ys → CodesOk tb L P ds H (a ++ b) (Codes.append xs ys)
  | [], _, (), _, _, h => h
  | _ :: _, _, (_, xs), ys, ⟨h, hs⟩, h' => ⟨h, codesOk_append xs ys hs h'⟩

theorem codeOk_var : {Γ : List Ty} → {t : Ty} → (v : Var Γ t) → (σ : Codes L Γ) → CodesOk tb L P ds H Γ σ →
    CodeOk tb L P ds H t (v.code σ)
  | _ :: _, _, .here, (_, _), ⟨h, _⟩ => h
  | _ :: _, _, .there v, (_, ss), ⟨_, h⟩ => codeOk_var v ss h

theorem avail_int : Avail tb L T .int := ⟨rfl, fun _ => by simp only [Layout.HasWith]⟩
theorem avail_str : Avail tb L T .str := ⟨rfl, fun _ => by simp only [Layout.HasWith]⟩

end

def DslDefaults (L : Layout) (T : TypeTable) (D : Dsl → List Ty → Prop) (dsl : (k : Dsl) → (a : List Ty) → Option (Term (L.sort (.dsl k a))))
    (fx : Bool) : Prop :=
  ∀ k a, (Ty.dsl k a).sorted T = true → (fx = false → (Ty.dsl k a).isStructureFree T = true) → D k a → (dsl k a).isSome = true

section
variable {L : Layout} {D : Dsl → List Ty → Prop} {dsl : (k : Dsl) → (a : List Ty) → Option (Term (L.sort (.dsl k a)))}
  {fx : Bool}

theorem mapMemM_isSome {α β : Type} : {xs : List α} → {f : (x : α) → x ∈ xs → Option β} →
    (∀ x hx, (f x hx).isSome = true) → (mapMemM xs f).isSome = true
  | [], _, _ => rfl
  | x :: xs, f, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h x List.mem_cons_self)
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1
      (mapMemM_isSome (xs := xs) (f := fun y hy => f y (List.mem_cons_of_mem _ hy)) fun y hy => h y _)
    simp only [mapMemM, hb, hbs, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.isSome_some]

theorem onFirst_isSome {α β : Type} {d : Option β} {xs : List α} {f : (x : α) → x ∈ xs → Option β} (hd : d.isSome = true)
    (h : ∀ x hx, (f x hx).isSome = true) : (onFirst d xs f).isSome = true := by
  cases xs with
  | nil => exact hd
  | cons x xs => exact h x _

/-- `defaultsWith` of types each of which has a default (the induction hypothesis of `defaultWith_isSome`). -/
theorem defaultsWith_isSome_of {ts : List Ty} (h : ∀ t ∈ ts, (defaultWith L dsl T t).isSome = true) :
    (defaultsWith L dsl T ts).isSome = true :=
  mapMemM_isSome fun t ht => by obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (h t ht); simp [hx]

theorem defaultWith_isSome (hd : DslDefaults L T D dsl fx) : (t : Ty) → Layout.HasWith L D T t → t.sorted T = true →
    (fx = false → t.isStructureFree T = true) → (defaultWith L dsl T t).isSome = true
  | .int, _, _, _ | .point _, _, _, _ | .str, _, _, _ | .span, _, _, _ | .bool, _, _, _ => by
    simp only [defaultWith, Option.isSome_some]
  | .adt i a, hh, hs, hx => by
    obtain ⟨hv, hf⟩ := Layout.HasWith_adt.1 hh
    obtain ⟨⟨d, n⟩, hd'⟩ := Option.isSome_iff_exists.1 hf
    simp only [Ty.sorted_adt, List.all_eq_true] at hs
    have hx' : fx = false → ∀ v ∈ TypeDecl.altsAt T i a, ∀ t ∈ v.tys, t.isStructureFree T = true :=
      fun h => Ty.isStructureFree_adt_iff.1 (hx h)
    have h : (firstWith L dsl T (TypeDecl.altsAt T i a)).isSome = true :=
      onFirst_isSome rfl fun v hv' => defaultsWith_isSome_of fun t ht =>
        defaultWith_isSome hd t (hv v hv' t ht) (hs v hv' t ht) fun h => hx' h v hv' t ht
    obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.1 h
    simp [defaultWith_adt, hd', hxs]
  | .tuple ts, hh, hs, hx => by
    obtain ⟨hv, hf⟩ := Layout.HasWith_tuple.1 hh
    obtain ⟨⟨d, n⟩, hd'⟩ := Option.isSome_iff_exists.1 hf
    simp only [Ty.sorted_tuple, Ty.sorteds_iff] at hs
    have hx' : fx = false → ∀ t ∈ ts, t.isStructureFree T = true :=
      fun h => Ty.isStructureFrees_iff.1 (by simpa using hx h)
    obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.1
      (defaultsWith_isSome_of (L := L) (dsl := dsl) (T := T) (ts := ts) fun t ht =>
        defaultWith_isSome hd t (hv t ht) (hs t ht) fun h => hx' h t ht)
    simp [defaultWith_tuple, hd', hxs]
  | .id, hh, _, _ => by
    obtain ⟨⟨d, n⟩, hd'⟩ := Option.isSome_iff_exists.1 (Layout.HasWith_id.1 hh)
    simp [defaultWith, hd']
  | .bag t, hh, hs, hx => by
    obtain ⟨hv, ht, hf⟩ := Layout.HasWith_bag.1 hh
    obtain ⟨⟨d, n⟩, hd'⟩ := Option.isSome_iff_exists.1 hf
    obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 ht
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.1
      (defaultWith_isSome hd t hv (by simpa using hs) (by simpa using hx))
    simp [defaultWith, Layout.coll?_of hd' hdt, hx']
  | .list t, hh, hs, hx => by
    obtain ⟨hv, ht, hf⟩ := Layout.HasWith_list.1 hh
    obtain ⟨⟨d, n⟩, hd'⟩ := Option.isSome_iff_exists.1 hf
    obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 ht
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.1
      (defaultWith_isSome hd t hv (by simpa using hs) (by simpa using hx))
    simp [defaultWith, Layout.coll?_of hd' hdt, hx']
  | .table k w, hh, hs, hx => by
    obtain ⟨hk, hw, ht, hf⟩ := Layout.HasWith_table.1 hh
    simp only [Ty.sorted_table, Bool.and_eq_true] at hs
    have hx2 : fx = false → k.isStructureFree T = true ∧ w.isStructureFree T = true := fun h => by simpa using hx h
    obtain ⟨⟨d, n⟩, hd'⟩ := Option.isSome_iff_exists.1 hf
    obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 ht
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.1 (defaultWith_isSome hd k hk hs.1 fun h => (hx2 h).1)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (defaultWith_isSome hd w hw hs.2 fun h => (hx2 h).2)
    simp [defaultWith, Layout.coll?_of hd' hdt, hx', hy]
  | .dsl k a, hD, hs, hx => by rw [defaultWith]; exact hd k a hs hx (Layout.HasWith_dsl.1 hD)
  | .fn .., _, hs, _ | .param _, _, hs, _ => by simp at hs
termination_by t => t.size T

theorem defaultsWith_isSome (hd : DslDefaults L T D dsl fx) (ts : List Ty) (hh : Layout.HasWiths L D T ts)
    (hs : Ty.sorteds T ts = true) (hx : fx = false → Ty.isStructureFrees T ts = true) :
    (defaultsWith L dsl T ts).isSome = true := by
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

theorem defaultT_isSome (hL : SortedLayout L T) {t : Ty} (h : L.Has T t) (hs : t.sorted T = true) : (defaultT L T t).isSome = true := by
  refine defaultWith_isSome (fx := true) ?_ t h hs (by simp)
  intro k a hks _ hD
  by_cases hk : ∃ e, k = .request ∧ a = [e]
  · obtain ⟨e, rfl, rfl⟩ := hk
    obtain ⟨hfs, hf⟩ := hD
    obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hf
    simp only [requestDefault, hd, Layout.firstRequestFields_eq]
    cases hh : (L.requestFields e).head? with
    | none => rfl
    | some fs =>
      obtain ⟨hso, hda⟩ := requestFields_sorted hL (List.mem_of_mem_head? hh)
      have hd' := defaultsWith_isSome (D := fun _ _ => True) (fx := false)
        (dsl := freshDefault L) (fun k a _ hx _ => by
          obtain rfl := sorted_dsl_isStructureFree (hx rfl); rfl) fs (hfs fs (List.mem_of_mem_head? hh)) hso
          (fun _ => by simpa using hda)
      obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.1 hd'
      simp [hys]
  · rw [Ty.sorted_dsl fun e he ha => hk ⟨e, he, ha⟩] at hks
    cases k <;> first | rfl | simp at hks

end

section
variable {L : Layout}

structure Got (tb : Nat) (L : Layout) (T : TypeTable) (t : Ty) : Prop where
  has : L.Has T t
  sorted : t.sorted T = true
  within : t.within tb = true

theorem got_of_find (hL : SortedLayout L T) {t : Ty} (ha : Avail tb L T t) {x : Nat × Nat} (h : L.find? t = some x) : Got tb L T t :=
  ⟨has_of_find hL ha h, sorted_of_find hL h, ha.within⟩

theorem avail_of_got {t : Ty} (h : Got tb L T t) : Avail tb L T t := ⟨h.within, fun _ => h.1⟩

theorem foundOf_sound (hL : SortedLayout L T) {t : Ty} (ha : Avail tb L T t) (hf : L.Has T t → (L.find? t).isSome = true) :
    Sound tb (fun _ => Got tb L T t) (Found.of L T t) := by
  unfold Found.of; split
  · rename_i d n h; exact got_of_find hL ha h
  · rename_i h
    have := sound_lacks (o := L.find? t) ha hf
    rw [h] at this; exact this

theorem tupleD_sound (hL : SortedLayout L T) {ts : List Ty} (ha : Avail tb L T (.tuple ts)) :
    Sound tb (fun d => (∃ n, L.find? (.tuple ts) = some (d, n)) ∧ Got tb L T (.tuple ts)) (tupleD L T ts) := by
  unfold tupleD; split
  · rename_i d n h; exact ⟨⟨n, h⟩, got_of_find hL ha h⟩
  · rename_i h
    cases hg : (lacks T (.tuple ts)).isLayout with
    | false => exact reportable_one ⟨hg, within_lacks ha.within⟩
    | true => have := (Layout.HasWith_tuple.1 (ha (lacks_gap hg))).2; simp [h] at this

theorem sound_of_some {α : Type} {x : Except EncodeGaps α} {q : α → Prop}
    (h : Sound tb (fun o => ∀ p, o = some p → q p) (some <$> x)) : Sound tb q x := by
  cases x with
  | error => exact h
  | ok a => exact h a rfl

theorem adtCtor_sound {i : Nat} {a : List Ty} (ha : Avail tb L T (.adt i a)) (k : Nat)
    (fs : List (Σ s, Term s)) : Sound tb (fun _ => True) (adtCtor L T i a k fs) := by
  unfold adtCtor; split
  · trivial
  · rename_i h
    cases hg : (lacks T (.adt i a)).isLayout with
    | false => exact reportable_one ⟨hg, within_lacks ha.within⟩
    | true => have := (Layout.HasWith_adt.1 (ha (lacks_gap hg))).2; simp [h] at this

theorem collD_sound (hL : SortedLayout L T) {c : Ty} {item : List Ty} (ha : Avail tb L T c)
    (hf : L.Has T c → (L.find? c).isSome = true ∧ (L.find? (.tuple (Ty.bool :: item))).isSome = true) :
    Sound tb (fun r => L.find? c = some (r.1, r.2.1) ∧ Got tb L T c) (collD L T c item) := by
  unfold collD
  cases hc : L.coll? c item with
  | some r =>
    obtain ⟨d, n, dt⟩ := r
    have h := (Layout.coll?_eq.1 hc).1
    exact ⟨h, got_of_find hL ha h⟩
  | none =>
    cases hg : (lacks T c).isLayout with
    | false => exact reportable_one ⟨hg, within_lacks ha.within⟩
    | true =>
      have := Layout.coll?_isSome.2 (hf (ha (lacks_gap hg)))
      rw [hc] at this; cases this

theorem defaultSE_ok (hL : SortedLayout L T) {t : Ty} (h : Got tb L T t) : ∃ x, defaultSE L T t = .ok x := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (defaultT_isSome hL h.1 h.2)
  exact ⟨x, need_ok.2 (by simp [defaultS, hx])⟩

theorem defaultsS_isSome (hL : SortedLayout L T) : {item : List Ty} → (∀ t ∈ item, L.Has T t ∧ t.sorted T = true) →
    (defaultsS L T item).isSome = true
  | [], _ => rfl
  | t :: ts, h => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (defaultT_isSome hL (h t (by simp)).1 (h t (by simp)).2)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (defaultsS_isSome hL (item := ts) fun u hu => h u (by simp [hu]))
    simp [defaultsS, defaultS, hx, hy]

theorem defaultItems_ok (hL : SortedLayout L T) {item : List Ty} (h : ∀ t ∈ item, L.Has T t ∧ t.sorted T = true) :
    ∃ x, defaultItems L T item = .ok x := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (defaultsS_isSome hL h)
  exact ⟨x, need_ok.2 hx⟩

theorem emptySlots_ok (hL : SortedLayout L T) {item : List Ty} (h : ∀ t ∈ item, L.Has T t ∧ t.sorted T = true) (n : Nat) :
    ∃ x, emptySlots L T item n = .ok x := by
  obtain ⟨x, hx⟩ := defaultItems_ok hL h
  exact ⟨_, by simp [emptySlots, hx]; rfl⟩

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

theorem collOf_sound (hL : SortedLayout L T) {c : Ty} {item : List Ty} (S : List (Slot (item.map L.sort))) (ha : Avail tb L T c)
    (hf : L.Has T c → (L.find? c).isSome = true ∧ (L.find? (.tuple (Ty.bool :: item))).isSome = true)
    {hs : L.sort c = .dt (L.dtOf c)} (hi : Got tb L T c → ∀ t ∈ item, Got tb L T t) : Sound tb (fun _ => True) (collOf L T c item S hs) := by
  unfold collOf
  refine sound_bind (collD_sound hL ha hf) fun r hr => ?_
  obtain ⟨x, hx⟩ := defaultItems_ok hL fun t ht => ⟨(hi hr.2 t ht).1, (hi hr.2 t ht).2⟩
  simp only [hx]; trivial

theorem listOf_sound (hL : SortedLayout L T) {t : Ty} (items : List (Term (L.sort t))) (ha : Avail tb L T (.list t)) :
    Sound tb (fun _ => True) (listOf L T t items) := by
  unfold listOf
  refine sound_bind (collD_sound hL ha fun h => ⟨(Layout.HasWith_list.1 h).2.2, (Layout.HasWith_list.1 h).2.1⟩)
    fun r hr => ?_
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (defaultT_isSome hL (got_list hr.2).1.1 (got_list hr.2).1.2)
  have hx' : need (lacks T t) (defaultS L T t) = .ok x := need_ok.2 (by simp [defaultS, hx])
  simp only [hx']
  split <;> trivial

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite}

theorem sound_need_unencodable {α : Type} {l : Unencodable} {o : Option α} (hw : l.within tb = true) :
    Sound tb (fun a => o = some a) (need (.unencodable l) o) :=
  sound_need (fun _ => rfl) hw

mutual
theorem encodePat_sound (hL : SortedLayout L T) : {t : Ty} → {Δ : List Ty} → (p : Pat T t Δ) → (s : Code L t) →
    CodeOk tb L P ds H t s → Sound tb (fun r => CodesOk tb L P ds H Δ r.2) (encodePat L p s)
  | _, _, .wild, _, _ => trivial
  | _, _, .bind, _, h => ⟨h, trivial⟩
  | _, _, .int _, _, _ => trivial
  | _, _, .str lit, _, _ => trivial
  | _, _, .bool _, _, _ => trivial
  | _, _, @Pat.tuple _ ts _ ps, s, h => by
    simp only [encodePat]
    refine sound_bind (foundOf_sound hL h fun g => (Layout.HasWith_tuple.1 g).2) fun _ hd =>
      sound_bind (sound_need_unencodable hd.within) fun fs hfs => ?_
    exact encodePats_sound hL ps fs (codesOk_ofItems hfs
      fun t ht => avail_of_got (got_tuple hd t ht))
  | _, _, @Pat.ctor _ i args _ v ps, s, h => by
    simp only [encodePat]
    refine sound_bind (foundOf_sound hL h fun g => (Layout.HasWith_adt.1 g).2) fun _ hd =>
      sound_bind (sound_need_unencodable (Ty.within_tuple.2
        (TypeDecl.altsAt_within hd.within _ (List.get_mem _ _)))) fun fs hfs => ?_
    refine sound_bind (encodePats_sound hL ps fs (codesOk_ofItems hfs
      fun t ht => avail_of_got (got_adt hd _ (List.get_mem _ _) t ht)))
      fun ⟨m', δ⟩ hδ => ?_
    exact hδ
  | _, _, .as p, s, h => by
    simp only [encodePat]
    exact sound_bind (encodePat_sound hL p s h) fun ⟨m, δ⟩ hδ => codesOk_append _ _ hδ ⟨h, trivial⟩
theorem encodePats_sound (hL : SortedLayout L T) : {ts : List Ty} → {Δ : List Ty} → (ps : Pats T ts Δ) → (ss : Codes L ts) →
    CodesOk tb L P ds H ts ss → Sound tb (fun r => CodesOk tb L P ds H Δ r.2) (encodePats L ps ss)
  | _, _, .nil, (), _ => trivial
  | _, _, .cons p ps, (s, ss), ⟨h, hs⟩ => by
    simp only [encodePats]
    exact sound_bind (encodePat_sound hL p s h) fun ⟨m1, δ1⟩ h1 =>
      sound_bind (encodePats_sound hL ps ss hs) fun ⟨m2, δ2⟩ h2 => codesOk_append _ _ h1 h2
end

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite}

theorem sound_sortedE {t : Ty} {c : Code L t} (hw : t.within tb = true) :
    Sound tb (fun x => Code.sorted? t c = some x) (Code.sortedE t c) :=
  sound_need (fun _ => rfl) hw

theorem within_avails {ts : List Ty} (h : ∀ t ∈ ts, Avail tb L T t) : (Ty.tuple ts).within tb = true :=
  Ty.within_tuple.2 fun t ht => (h t ht).within

theorem sound_mapM {α β : Type} {g : α → Except EncodeGaps β} : (xs : List α) → (∀ x ∈ xs, Sound tb (fun _ => True) (g x)) →
    Sound tb (fun _ => True) (xs.mapM g)
  | [], _ => trivial
  | x :: xs, h => by
    rw [List.mapM_cons]
    exact sound_bind (h x (by simp)) fun _ _ =>
      sound_bind (sound_mapM xs fun y hy => h y (by simp [hy])) fun _ _ => trivial

theorem slotTerms_sound {ps : List Ty} {r : Ty} {ss : List SmtSort} {f : Code L (.fn ps r)}
    (hf : CodeOk tb L P ds H (.fn ps r) f) (hps : ∀ t ∈ ps, Avail tb L T t) (hr : Avail tb L T r) (S : List (Slot ss))
    (hss : ps.map L.sort = ss) : Sound tb (fun _ => True) (slotTerms f S hss) := by
  unfold slotTerms
  refine sound_mapM S fun sl _ => ?_
  unfold slotApply
  refine sound_bind (sound_bind (sound_need_unencodable (within_avails hps)) fun xs hxs =>
    hf xs (codesOk_ofItems hxs hps) hr) fun _ _ => ?_
  exact sound_bind (sound_need (fun _ => rfl) hr.within) fun _ _ => trivial

theorem slotTerms_sound1 {a r : Ty} {f : Code L (.fn [a] r)} (hf : CodeOk tb L P ds H (.fn [a] r) f)
    (ha : Got tb L T a) (hr : Avail tb L T r) (S : List (Slot [L.sort a])) : Sound tb (fun _ => True) (slotTerms f S) :=
  slotTerms_sound hf (by simpa using avail_of_got ha) hr S rfl

theorem slotTerms_sound2 {k v r : Ty} {f : Code L (.fn [k, v] r)} (hf : CodeOk tb L P ds H (.fn [k, v] r) f)
    (hk : Got tb L T k) (hv : Got tb L T v) (hr : Avail tb L T r) (S : List (Slot [L.sort k, L.sort v])) :
    Sound tb (fun _ => True) (slotTerms f S) :=
  slotTerms_sound hf (by simp [avail_of_got hk, avail_of_got hv]) hr S rfl

theorem eqFns_build_sound {ts : List Ty} {f : (t : Ty) → t ∈ ts → Except EncodeGaps (EqT (L.sort t))}
    (h : ∀ t ht, Sound tb (fun _ => True) (f t ht)) : Sound tb (fun _ => True) (EqFns.build ts f) := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    unfold EqFns.build
    exact sound_bind (h t _) fun _ _ => sound_bind (ih fun u hu => h u _) fun _ _ => trivial

theorem eqFnss_build_sound {vs : List (Alt Ty)} {f : (a : Alt Ty) → a ∈ vs → Except EncodeGaps (EqFns L a.tys)}
    (h : ∀ a ha, Sound tb (fun _ => True) (f a ha)) : Sound tb (fun _ => True) (EqFnss.build vs f) := by
  induction vs with
  | nil => trivial
  | cons a vs ih =>
    unfold EqFnss.build
    exact sound_bind (h a _) fun _ _ => sound_bind (ih fun b hb => h b _) fun _ _ => trivial

theorem eqFn_sound (hL : SortedLayout L T) : (t : Ty) → Avail tb L T t → Sound tb (fun _ => True) (eqFn L T t)
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => by unfold eqFn; trivial
  | .dsl _ _, ha => by unfold eqFn; split <;> first | trivial | exact reportable_one ⟨rfl, ha.within⟩
  | .tuple ts, ha => by
    unfold eqFn; split
    · trivial
    · exact sound_bind (foundOf_sound hL ha fun h => (Layout.HasWith_tuple.1 h).2) fun _ hd =>
        sound_bind (eqFns_build_sound fun t ht => eqFn_sound hL t (avail_of_got (got_tuple hd t ht))) fun _ _ => trivial
  | .adt i a, ha => by
    unfold eqFn; split
    · trivial
    · refine sound_bind (foundOf_sound hL ha fun h => (Layout.HasWith_adt.1 h).2) fun _ hd => ?_
      exact sound_bind (eqFnss_build_sound fun v hv => eqFns_build_sound fun t ht =>
        eqFn_sound hL t (avail_of_got (got_adt hd v hv t ht))) fun _ _ => trivial
  | .bag a, ha => by
    unfold eqFn
    refine sound_bind (collD_sound hL ha fun h => ⟨(Layout.HasWith_bag.1 h).2.2, (Layout.HasWith_bag.1 h).2.1⟩)
      fun _ hr => ?_
    exact sound_bind (eqFn_sound hL a (avail_of_got (got_bag hr.2).1)) fun _ _ => trivial
  | .table k v, ha => by
    unfold eqFn
    refine sound_bind (collD_sound hL ha fun h => ⟨(Layout.HasWith_table.1 h).2.2.2, (Layout.HasWith_table.1 h).2.2.1⟩)
      fun _ hr => ?_
    obtain ⟨dv, hdv⟩ := defaultSE_ok hL (got_table hr.2).2.1
    refine sound_bind_ok hdv ?_
    exact sound_bind (eqFn_sound hL k (avail_of_got (got_table hr.2).1)) fun _ _ =>
      sound_bind (eqFn_sound hL v (avail_of_got (got_table hr.2).2.1)) fun _ _ => trivial
  | .list a, ha => by
    unfold eqFn
    refine sound_bind (collD_sound hL ha fun h => ⟨(Layout.HasWith_list.1 h).2.2, (Layout.HasWith_list.1 h).2.1⟩)
      fun _ hr => ?_
    obtain ⟨dv, hdv⟩ := defaultSE_ok hL (got_list hr.2).1
    refine sound_bind_ok hdv ?_
    exact sound_bind (eqFn_sound hL a (avail_of_got (got_list hr.2).1)) fun _ _ => trivial
  | .fn .., ha | .param _, ha => by unfold eqFn; exact reportable_one ⟨rfl, ha.within⟩
termination_by t => t.size T

theorem eqCode_sound (hL : SortedLayout L T) {t : Ty} (x y : Code L t) (hx : CodeOk tb L P ds H t x) (hw : t.within tb = true) :
    Sound tb (fun _ => True) (eqCode L T t x y) := by
  unfold eqCode
  have hf : Sound tb (fun _ => True) (eqFn L T t) := by
    cases t with
    | dsl k a => unfold eqFn; split <;> first | trivial | exact reportable_one ⟨rfl, hw⟩
    | fn => unfold eqFn; exact reportable_one ⟨rfl, hw⟩
    | _ => exact eqFn_sound hL _ hx
  exact sound_bind hf fun _ _ => sound_bind (sound_sortedE hw) fun _ _ => sound_bind (sound_sortedE hw) fun _ _ => trivial

theorem encodeBin_sound (hL : SortedLayout L T) {a b c : Ty} (op : BinOp T a b c) (x : Code L a) (y : Code L b)
    (hx : CodeOk tb L P ds H a x) (ha : a.within tb = true) (hc : Avail tb L T c) :
    Sound tb (fun r => CodeOk tb L P ds H c r) (encodeBin L op x y) := by
  cases op with
  | eq => exact sound_bind (eqCode_sound hL x y hx ha) fun _ _ => hc
  | ne => exact sound_bind (eqCode_sound hL x y hx ha) fun _ _ => hc
  | add | sub | mul | div | mod | lt | le | gt | ge | and | or | concat => exact hc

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
variable {L : Layout}

theorem tupleD_of_find {ts : List Ty} (h : (L.find? (.tuple ts)).isSome = true) : ∃ d, tupleD L T ts = .ok d := by
  obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 h
  exact ⟨d, by simp [tupleD, hd]⟩

theorem lacksKind_gap {name : String} {fields : List Ty} (h : (lacksKind T name fields).isLayout = true) :
    Ty.sorteds T fields = true ∧ (Ty.tuple fields).isStructureFree T = true := by
  unfold lacksKind at h
  split at h
  · cases h
  · split at h
    · rename_i h1 h2; simp at h1; exact ⟨h2, h1⟩
    · cases h

theorem within_lacksKind {name : String} {fields : List Ty} (h : (Ty.tuple fields).within tb = true) :
    (lacksKind T name fields).within tb = true := by
  unfold lacksKind; split
  · exact h
  · split
    · rfl
    · exact h

theorem mem_of_findIdx {α : Type} {p : α → Bool} {xs : List α} {k : Nat} (h : xs.findIdx? p = some k) :
    ∃ x ∈ xs, p x = true := by
  have : (xs.findIdx? p).isSome = true := by simp [h]
  simpa [List.findIdx?_isSome, List.any_eq_true] using this

theorem externalT_sound (hL : SortedLayout L T) (key : ExternalKey) (payload : Term (L.sort key.payload)) (ens response : List (Σ s, Term s))
    (he : Avail tb L T (.dsl .request [key.event]))
    (hk : Ty.sorteds T key.fields = true → (Ty.tuple key.fields).isStructureFree T = true → key ∈ L.externals)
    (hw : (Ty.tuple key.fields).within tb = true) :
    Sound tb (fun _ => True) (externalT L T key payload ens response) := by
  unfold externalT
  refine sound_bind (foundOf_sound hL he fun h => (Layout.HasWith_dsl.1 h).2) fun _ hd => ?_
  rw [needLazy_eq]
  refine sound_bind (sound_need (fun hn => ?_) (within_lacksKind hw)) fun k hk' => ?_
  · cases hg : (lacksKind T key.name.name key.fields).isLayout with
    | false => rfl
    | true =>
      obtain ⟨h1, h2⟩ := lacksKind_gap hg
      have hm : key ∈ L.externalsOf key.event := List.mem_filter.2 ⟨hk h1 h2, by simp [Ty_same_self]⟩
      have : ((L.externalsOf key.event).findIdx? (· == key)).isSome = true := by
        simpa [List.findIdx?_isSome, List.any_eq_true] using hm
      simp [hn] at this
  · obtain ⟨x, hx, hxs⟩ := mem_of_findIdx hk'
    obtain rfl := eq_of_beq hxs
    have hf : Layout.HasWiths L (fun _ _ => True) T x.fields :=
      (Layout.HasWith_dsl.1 hd.1).1 _ (List.mem_append_left _ (List.mem_map_of_mem hx))
    obtain ⟨de, hde⟩ := tupleD_of_find (T := T) (Layout.HasWith_tuple.1 (hf (.tuple x.ensures.keyΓ) (by simp [ExternalKey.fields]))).2
    obtain ⟨da, hda⟩ := tupleD_of_find (T := T) (Layout.HasWith_tuple.1 (hf (.tuple x.response.Γ) (by simp [ExternalKey.fields]))).2
    simp only [hde, hda]; trivial

theorem ownT_sound (hL : SortedLayout L T) (key : OwnKey) (payload : Term (L.sort key.payload)) (response : List (Σ s, Term s))
    (he : Avail tb L T (.dsl .request [key.event]))
    (hk : Ty.sorteds T key.fields = true → (Ty.tuple key.fields).isStructureFree T = true → key ∈ L.owns)
    (hw : (Ty.tuple key.fields).within tb = true) :
    Sound tb (fun _ => True) (ownT L T key payload response) := by
  unfold ownT
  refine sound_bind (foundOf_sound hL he fun h => (Layout.HasWith_dsl.1 h).2) fun _ hd => ?_
  rw [needLazy_eq]
  refine sound_bind (sound_need (fun hn => ?_) (within_lacksKind hw)) fun k hk' => ?_
  · cases hg : (lacksKind T key.name.name key.fields).isLayout with
    | false => rfl
    | true =>
      obtain ⟨h1, h2⟩ := lacksKind_gap hg
      have hm : key ∈ L.ownsOf key.event := List.mem_filter.2 ⟨hk h1 h2, by simp [Ty_same_self]⟩
      have : ((L.ownsOf key.event).findIdx? (· == key)).isSome = true := by
        simpa [List.findIdx?_isSome, List.any_eq_true] using hm
      simp [hn] at this
  · obtain ⟨x, hx, hxs⟩ := mem_of_findIdx hk'
    obtain rfl := eq_of_beq hxs
    have hf : Layout.HasWiths L (fun _ _ => True) T x.fields :=
      (Layout.HasWith_dsl.1 hd.1).1 _ (List.mem_append_right _ (List.mem_map_of_mem hx))
    have ha : (L.find? (.tuple x.response.Γ)).isSome = true := by
      cases x <;> exact (Layout.HasWith_tuple.1 (hf _ (by simp [OwnKey.fields, OwnKey.response]))).2
    obtain ⟨da, hda⟩ := tupleD_of_find (T := T) ha
    simp only [hda]; trivial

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
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite}

theorem closure_within (hC : Covers tb L P ds) {t : Ty} {c : ClosureCode} (h : ClosureOk P t c) :
    (Ty.tuple c.key.Γ).within tb = true := by
  obtain ⟨s, hs, -, hΓ⟩ := h
  rw [← hΓ]
  exact hC.sites _ (mem_sitesOf.1 hs)

theorem avail_bool : Avail tb L T Ty.bool := ⟨rfl, fun _ => by simp only [Layout.HasWith]⟩

theorem has_bag_coll {a : Ty} (h : L.Has T (.bag a)) :
    (L.find? (.bag a)).isSome = true ∧ (L.find? (.tuple [Ty.bool, a])).isSome = true :=
  ⟨(Layout.HasWith_bag.1 h).2.2, (Layout.HasWith_bag.1 h).2.1⟩

theorem has_table_coll {k v : Ty} (h : L.Has T (.table k v)) :
    (L.find? (.table k v)).isSome = true ∧ (L.find? (.tuple [Ty.bool, k, v])).isSome = true :=
  ⟨(Layout.HasWith_table.1 h).2.2.2, (Layout.HasWith_table.1 h).2.2.1⟩

theorem collD_bag (hL : SortedLayout L T) {a : Ty} (h : Avail tb L T (.bag a)) :
    Sound tb (fun r => L.find? (.bag a) = some (r.1, r.2.1) ∧ Got tb L T (.bag a)) (collD L T (.bag a) [a]) :=
  collD_sound hL h fun h => by simp only [Layout.HasWith] at h; exact ⟨h.2.2, h.2.1⟩

theorem collD_list (hL : SortedLayout L T) {a : Ty} (h : Avail tb L T (.list a)) :
    Sound tb (fun r => L.find? (.list a) = some (r.1, r.2.1) ∧ Got tb L T (.list a)) (collD L T (.list a) [a]) :=
  collD_sound hL h fun h => by simp only [Layout.HasWith] at h; exact ⟨h.2.2, h.2.1⟩

theorem collD_table (hL : SortedLayout L T) {k v : Ty} (h : Avail tb L T (.table k v)) :
    Sound tb (fun r => L.find? (.table k v) = some (r.1, r.2.1) ∧ Got tb L T (.table k v)) (collD L T (.table k v) [k, v]) :=
  collD_sound hL h fun h => by simp only [Layout.HasWith] at h; exact ⟨h.2.2.2, h.2.2.1⟩

theorem lookupCode_sound (hL : SortedLayout L T) {k v : Ty} (t : Term (L.sort (.table k v))) (key : Term (L.sort k)) (h : Avail tb L T (.table k v)) :
    Sound tb (fun _ => Got tb L T (.table k v)) (lookupCode L T k v t key) := by
  unfold lookupCode
  refine sound_bind (collD_table hL h) fun _ hr =>
    sound_bind (eqFn_sound hL k (avail_of_got (got_table hr.2).1)) fun _ _ => ?_
  obtain ⟨dv, hdv⟩ := defaultSE_ok hL (got_table hr.2).2.1
  simp only [hdv]; exact hr.2

theorem pickCode_sound (hL : SortedLayout L T) (lt : Term .int → Term .int → Term .bool) {a : Ty} (b : Term (L.sort (.bag a))) {f : Code L (.fn [a] .int)}
    (hb : Avail tb L T (.bag a)) (hf : CodeOk tb L P ds H (.fn [a] .int) f) (hr : Avail tb L T (Ty.result a Ty.pickError)) :
    Sound tb (fun _ => True) (pickCode L T lt a b f) := by
  unfold pickCode
  refine sound_bind (collD_bag hL hb) fun _ hc => ?_
  have ha := (got_bag hc.2).1
  refine sound_bind (slotTerms_sound1 hf ha avail_int _) fun _ _ => ?_
  obtain ⟨dv, hdv⟩ := defaultSE_ok hL ha
  refine sound_bind_ok hdv ?_
  have hres : L.Has T (Ty.result a Ty.pickError) :=
    hr (by simp [Ty.result, Ty.pickError, ha.2])
  have hpe : Avail tb L T Ty.pickError :=
    ⟨(Ty.within_result_args hr.within).2, fun _ =>
      (Layout.HasWith_adt.1 hres).1 ⟨"Error", [⟨none, Ty.pickError⟩]⟩ (by simp) Ty.pickError (by simp)⟩
  refine sound_bind (adtCtor_sound hr _ _) fun _ _ => ?_
  refine sound_bind (adtCtor_sound hpe _ _) fun _ _ => sound_bind (adtCtor_sound hr _ _) fun _ _ => ?_
  refine sound_bind (adtCtor_sound hpe _ _) fun _ _ => sound_bind (adtCtor_sound hr _ _) fun _ _ => ?_
  trivial

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite}

theorem avail_date {u : TimeUnit} : Avail tb L T (.point u) := ⟨rfl, fun _ => by simp only [Layout.HasWith]⟩
theorem avail_span : Avail tb L T .span := ⟨rfl, fun _ => by simp only [Layout.HasWith]⟩

theorem ok_length {p : Prim} {args : List Ty} (h : p.ok T args = true) : args.length = p.sig.tvars.length :=
  (Prim.ok_iff.1 h).1

set_option hygiene false in
/-- Closes `t.within tb = true` for a type built from a primitive's type arguments, from `hw`, the primitive's own
type being within `tb`. -/
macro "prim_within" : tactic => `(tactic| (
  simp only [Prim.ty, Prim.sig, List.map, Ty.inst, Ty.insts, Ty.instss, Ty.instFields, Ty.within_fn, Ty.within_table,
    Ty.within_bag, Ty.within_list, Ty.within_dsl, Ty.within_tuple, Ty.within_adt, Ty.result, Ty.nil, Ty.option, Ty.pickError,
    List.mem_cons, List.not_mem_nil, forall_eq_or_imp, or_false, forall_eq, Alt.tys, List.map_cons, List.map_nil,
    implies_true, and_true, true_and, Unencodable.within, EncodeGap.within] at hw ⊢
  simp_all))

def HandleOk (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite) (h : HandleSite) : Prop :=
  h ∈ H ∧ (h.kind.isExternal = true → Declares ds h)

theorem primCode_sound (hC : Covers tb L P ds) (p : Prim) (lit : p.Lit) (args : List Ty) (h : p.ok T args = true)
    (hp : ∀ x ∈ handleOf p args lit, HandleOk ds H x) (hany : p.sends = true → (⟨none, none⟩ : SendSite).Covered L P H)
    (hw : (p.ty.inst args).within tb = true) :
    Sound tb (fun c => CodeOk tb L P ds H (p.ty.inst args) c) (primCode L p lit args h) := by
  have hL := hC.sorted
  match p, args, h, hw with
  | .length, _, _, _ => intro _ _ _; exact avail_int
  | .dateFromEpochDay, _, _, _ | .dateAddDays, _, _, _ => intro _ _ _; exact avail_date
  | .dateDaysBetween, _, _, _ => intro _ _ _; exact avail_int
  | .durationMilliseconds, _, _, _ | .durationSeconds, _, _, _ | .durationMinutes, _, _, _ | .durationHours, _, _, _
  | .durationAdd, _, _, _ => intro _ _ _; exact avail_span
  | .instantAdd, _, _, _ => intro _ _ _; exact avail_date
  | .instantDiff, _, _, _ => intro _ _ _; exact avail_span
  | .instantIsBefore, _, _, _ | .instantIsAfter, _, _, _ => intro _ _ _; exact avail_bool
  | .require, args, _, hw =>
    intro ⟨holds, rej, next, ()⟩ ⟨_, _, hn, _⟩ hr
    exact sound_bind (hn () trivial hr) fun _ _ => sound_bind (sound_sortedE (by prim_within)) fun _ _ =>
      sound_bind (adtCtor_sound hr _ _) fun _ _ => hr
  | .bagSize, args, _, _ =>
    intro ⟨b, ()⟩ ⟨hb, _⟩ _
    exact sound_bind (collD_bag hL hb) fun _ _ => avail_int
  | .bagFilter, args, _, _ =>
    intro ⟨b, f, ()⟩ ⟨hb, hf, _⟩ _
    exact sound_bind (collD_bag hL hb) fun _ hc =>
      sound_bind (slotTerms_sound1 hf (got_bag hc.2).1 avail_bool _) fun _ _ => hb
  | .bagCount, args, _, _ =>
    intro ⟨b, f, ()⟩ ⟨hb, hf, _⟩ _
    exact sound_bind (collD_bag hL hb) fun _ hc =>
      sound_bind (slotTerms_sound1 hf (got_bag hc.2).1 avail_bool _) fun _ _ => avail_int
  | .bagSum, args, _, _ =>
    intro ⟨b, f, ()⟩ ⟨hb, hf, _⟩ _
    exact sound_bind (collD_bag hL hb) fun _ hc =>
      sound_bind (slotTerms_sound1 hf (got_bag hc.2).1 avail_int _) fun _ _ => avail_int
  | .bagMap, args, _, hw =>
    intro ⟨b, f, ()⟩ ⟨hb, hf, _⟩ hr
    refine sound_bind (collD_bag hL hb) fun _ hc => ?_
    have hr' : Avail tb L T (.bag ((Ty.param 1).inst args)) := hr
    have hrb : Avail tb L T ((Ty.param 1).inst args) := ⟨by prim_within, fun hs => (Layout.HasWith_bag.1 (hr' (by simpa using hs))).1⟩
    exact sound_bind (slotTerms_sound1 hf (got_bag hc.2).1 hrb _) fun _ _ =>
      sound_bind (collOf_sound hL _ hr has_bag_coll fun h => by simpa using (got_bag h).1) fun _ _ => hr
  | .bagAny, args, _, _ =>
    intro ⟨b, f, ()⟩ ⟨hb, hf, _⟩ _
    exact sound_bind (collD_bag hL hb) fun _ hc =>
      sound_bind (slotTerms_sound1 hf (got_bag hc.2).1 avail_bool _) fun _ _ => avail_bool
  | .bagAll, args, _, _ =>
    intro ⟨b, f, ()⟩ ⟨hb, hf, _⟩ _
    exact sound_bind (collD_bag hL hb) fun _ hc =>
      sound_bind (slotTerms_sound1 hf (got_bag hc.2).1 avail_bool _) fun _ _ => avail_bool
  | .bagInsert, args, _, hw =>
    intro ⟨b, x, ()⟩ ⟨hb, _, _⟩ _
    exact sound_bind (collD_bag hL hb) fun _ _ => sound_bind (sound_sortedE (by prim_within)) fun _ _ => hb
  | .bagContains, args, _, hw =>
    intro ⟨b, x, ()⟩ ⟨hb, _, _⟩ _
    exact sound_bind (collD_bag hL hb) fun _ hc =>
      sound_bind (eqFn_sound hL _ (avail_of_got (got_bag hc.2).1)) fun _ _ =>
        sound_bind (sound_sortedE (by prim_within)) fun _ _ => avail_bool
  | .bagMinBy, args, _, _ =>
    intro ⟨b, f, ()⟩ ⟨hb, hf, _⟩ hr
    exact sound_mono (pickCode_sound hL _ b hb hf hr) fun _ _ => hr
  | .bagMaxBy, args, _, _ =>
    intro ⟨b, f, ()⟩ ⟨hb, hf, _⟩ hr
    exact sound_mono (pickCode_sound hL _ b hb hf hr) fun _ _ => hr
  | .tableNew, args, _, _ =>
    intro () _ hr
    refine sound_bind (collD_table hL hr) fun _ hc => ?_
    obtain ⟨S, hS⟩ := emptySlots_ok hL (item := [(Ty.param 0).inst args, (Ty.param 1).inst args]) (by
      have := got_table hc.2
      intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> first | exact ⟨this.1.1, this.1.2⟩ | exact ⟨this.2.1.1, this.2.1.2⟩) (_ : Nat)
    exact sound_bind_ok hS hr
  | .tableSize, args, _, hw =>
    intro ⟨t, ()⟩ ⟨ht, _⟩ _
    exact sound_bind (collD_table hL ht) fun _ _ => avail_int
  | .tableFilter, args, _, _ =>
    intro ⟨t, f, ()⟩ ⟨ht, hf, _⟩ _
    exact sound_bind (collD_table hL ht) fun _ hc =>
      sound_bind (slotTerms_sound2 hf (got_table hc.2).1 (got_table hc.2).2.1 avail_bool _) fun _ _ => ht
  | .tableMap, args, _, hw =>
    intro ⟨t, f, ()⟩ ⟨ht, hf, _⟩ hr
    refine sound_bind (collD_table hL ht) fun _ hc => ?_
    have hk := (got_table hc.2).1
    have hr' : Avail tb L T (.table ((Ty.param 0).inst args) ((Ty.param 2).inst args)) := hr
    have hrw : Avail tb L T ((Ty.param 2).inst args) := ⟨by prim_within, fun hs => (Layout.HasWith_table.1 (hr' (by simp [hk.2, hs]))).2.1⟩
    exact sound_bind (slotTerms_sound2 hf hk (got_table hc.2).2.1 hrw _) fun _ _ =>
      sound_bind (collOf_sound hL _ hr has_table_coll
        fun h => by have := got_table h; simp [this.1, this.2.1]) fun _ _ => hr
  | .tableKeys, args, _, _ =>
    intro ⟨t, ()⟩ ⟨ht, _⟩ hr
    exact sound_bind (collD_table hL ht) fun _ _ =>
      sound_mono (collOf_sound hL _ hr has_bag_coll fun h => by simpa using (got_bag h).1) fun _ _ => hr
  | .tableValues, args, _, _ =>
    intro ⟨t, ()⟩ ⟨ht, _⟩ hr
    exact sound_bind (collD_table hL ht) fun _ _ =>
      sound_mono (collOf_sound hL _ hr has_bag_coll fun h => by simpa using (got_bag h).1) fun _ _ => hr
  | .tableCount, args, _, _ =>
    intro ⟨t, f, ()⟩ ⟨ht, hf, _⟩ _
    exact sound_bind (collD_table hL ht) fun _ hc =>
      sound_bind (slotTerms_sound2 hf (got_table hc.2).1 (got_table hc.2).2.1 avail_bool _) fun _ _ => avail_int
  | .tableAny, args, _, _ =>
    intro ⟨t, f, ()⟩ ⟨ht, hf, _⟩ _
    exact sound_bind (collD_table hL ht) fun _ hc =>
      sound_bind (slotTerms_sound2 hf (got_table hc.2).1 (got_table hc.2).2.1 avail_bool _) fun _ _ => avail_bool
  | .tableAll, args, _, _ =>
    intro ⟨t, f, ()⟩ ⟨ht, hf, _⟩ _
    exact sound_bind (collD_table hL ht) fun _ hc =>
      sound_bind (slotTerms_sound2 hf (got_table hc.2).1 (got_table hc.2).2.1 avail_bool _) fun _ _ => avail_bool
  | .tableRemove, args, _, hw =>
    intro ⟨t, key, ()⟩ ⟨ht, _, _⟩ _
    exact sound_bind (collD_table hL ht) fun _ hc =>
      sound_bind (eqFn_sound hL _ (avail_of_got (got_table hc.2).1)) fun _ _ => sound_bind (sound_sortedE (by prim_within)) fun _ _ => ht
  | .tableInsert, args, _, hw =>
    intro ⟨t, key, val, ()⟩ ⟨ht, _, _, _⟩ _
    exact sound_bind (collD_table hL ht) fun _ hc =>
      sound_bind (eqFn_sound hL _ (avail_of_got (got_table hc.2).1)) fun _ _ => sound_bind (sound_sortedE (by prim_within)) fun _ _ =>
        sound_bind (sound_sortedE (by prim_within)) fun _ _ => ht
  | .bagFromList, args, _, _ =>
    intro ⟨items, ()⟩ ⟨hi, _⟩ hr
    exact sound_bind (collD_list hL hi) fun _ _ =>
      sound_mono (collOf_sound hL _ hr has_bag_coll fun h => by simpa using (got_bag h).1) fun _ _ => hr
  | .tableFromList, args, _, hw =>
    intro ⟨pairs, ()⟩ ⟨hpr, _⟩ hr
    refine sound_bind (collD_table hL hr) fun _ hc => sound_bind (collD_list hL hpr) fun _ hl => ?_
    refine sound_bind (eqFn_sound hL _ (avail_of_got (got_table hc.2).1)) fun _ _ =>
      sound_bind (tupleD_sound hL (avail_of_got (got_list hl.2).1)) fun _ _ => ?_
    obtain ⟨S, hS⟩ := emptySlots_ok hL (item := [(Ty.param 0).inst args, (Ty.param 1).inst args]) (by
      have := got_table hc.2
      intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> first | exact ⟨this.1.1, this.1.2⟩ | exact ⟨this.2.1.1, this.2.1.2⟩) (_ : Nat)
    exact sound_bind_ok hS hr
  | .tableGet, args, _, hw =>
    intro ⟨t, key, ()⟩ ⟨ht, _, _⟩ hr
    refine sound_bind (sound_sortedE (by prim_within)) fun _ _ => sound_bind (lookupCode_sound hL t _ ht) fun _ hc => ?_
    have hr' : Avail tb L T (Ty.result ((Ty.param 1).inst args) Ty.nil) := hr
    have hres : L.Has T (Ty.result ((Ty.param 1).inst args) Ty.nil) :=
      hr' (by simp [Ty.result, Ty.nil, (got_table hc).2.1.2])
    have hnil : Avail tb L T Ty.nil := ⟨(Ty.within_result_args hr.within).2, fun _ =>
      (Layout.HasWith_adt.1 hres).1 ⟨"Error", [⟨none, Ty.nil⟩]⟩ (by simp) Ty.nil (by simp)⟩
    exact sound_bind (adtCtor_sound hr _ _) fun _ _ => sound_bind (adtCtor_sound hnil _ _) fun _ _ =>
      sound_bind (adtCtor_sound hr _ _) fun _ _ => hr
  | .tableLookup, args, _, hw =>
    intro ⟨t, key, rej, next, ()⟩ ⟨ht, _, _, hn, _⟩ hr
    refine sound_bind (sound_sortedE (by prim_within)) fun _ _ => sound_bind (lookupCode_sound hL t _ ht) fun _ hc => ?_
    refine sound_bind (sound_need_unencodable (by prim_within)) fun fc hfc => ?_
    exact sound_bind (hn (fc, ()) ⟨codeOk_ofSorted? (hfc) (avail_of_got (got_table hc).2.1), trivial⟩ hr) fun _ _ =>
      sound_bind (sound_sortedE (by prim_within)) fun _ _ => sound_bind (adtCtor_sound hr _ _) fun _ _ => hr
  | .fresh, _, _, _ =>
    intro ⟨st, ix, ()⟩ _ hr
    exact sound_bind (foundOf_sound hL hr fun h => Layout.HasWith_id.1 h) fun _ _ => hr
  | .outsideId, _, _, _ =>
    intro ⟨nm, ()⟩ _ hr
    exact sound_bind (foundOf_sound hL hr fun h => Layout.HasWith_id.1 h) fun _ _ => hr
  | .externalCommand, args, h, _ => match args, ok_length h with
    | [_, _, _], _ => intro _ _ _; exact (hp _ rfl).2 rfl
  | .externalQuery, args, h, _ => match args, ok_length h with
    | [_, _], _ => intro ⟨_, ()⟩ ⟨he, _⟩ _; exact ⟨(hp _ rfl).2 rfl, he⟩
  | .command, args, h, _ => match args, ok_length h with | [_, _, _, _, _], _ => intro _ _ _; exact (hp _ rfl).1
  | .query, args, h, _ => match args, ok_length h with | [_, _, _, _], _ => intro _ _ _; exact (hp _ rfl).1
  | .ownCommand, args, h, _ => match args, ok_length h with | [_, _, _, _], _ => intro _ _ _; exact (hp _ rfl).1
  | .ownQuery, args, h, _ => match args, ok_length h with | [_, _, _], _ => intro _ _ _; exact (hp _ rfl).1
  | .requestExternalCommand, args, _, hw =>
    intro ⟨name, payload, oa, ()⟩ ⟨hn, _, ho, _⟩ hr
    have hi : ((Ty.param 1).inst args).within tb = true := by prim_within
    refine sound_bind (sound_sortedE hi) fun it _ => sound_bind (externalT_sound hL _ _ [] oa.env hr (fun hs hd => ?_)
      (Ty.within_tuple.2 fun t ht => ?_)) fun _ _ => hr
    rotate_left
    · simp only [ExternalKey.fields, Ensures.keyΓ, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact hi
      · rfl
      · exact closure_within hC ho
    obtain ⟨sh, hsh, hk⟩ := requestExternalCommand_shape hn ho hd
    rw [← hk] at hs hd ⊢
    exact hC.requests _ sh hsh hs hd
  | .requestExternalQuery, args, _, hw =>
    intro ⟨⟨name, ens⟩, payload, oa, ()⟩ ⟨⟨hn, he⟩, _, ho, _⟩ hr
    have hi : ((Ty.param 1).inst args).within tb = true := by prim_within
    refine sound_bind (sound_sortedE hi) fun it _ =>
      sound_bind (externalT_sound hL _ _ ens.env oa.env hr (fun hs hd => ?_) (Ty.within_tuple.2 fun t ht => ?_)) fun _ _ => hr
    rotate_left
    · simp only [ExternalKey.fields, Ensures.keyΓ, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact hi
      · exact closure_within hC he
      · exact closure_within hC ho
    obtain ⟨sh, hsh, hk⟩ := requestExternalQuery_shape hn he ho hd
    rw [← hk] at hs hd ⊢
    exact hC.requests _ sh hsh hs hd
  | .requestCommand, args, _, hw =>
    intro ⟨name, payload, oa, ()⟩ ⟨hn, _, ho, _⟩ hr
    have hi : ((Ty.param 2).inst args).within tb = true := by prim_within
    refine sound_bind (sound_sortedE hi) fun _ _ =>
      sound_bind (ownT_sound hL _ _ oa.env hr (fun hs hd => ?_) (Ty.within_tuple.2 fun t ht => ?_)) fun _ _ => hr
    rotate_left
    · simp only [OwnKey.fields, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact hi
      · exact closure_within hC ho
    obtain ⟨s, hs', hsite, hΓ⟩ := ho
    obtain ⟨⟨site, Γ⟩, env⟩ := oa
    simp only at hsite hΓ hs hd ⊢
    subst hsite hΓ
    exact (hany rfl).1 name _ _ _ _ hn s hs' hs hd
  | .requestQuery, args, _, hw =>
    intro ⟨name, payload, oa, ()⟩ ⟨hn, _, ho, _⟩ hr
    have hi : ((Ty.param 2).inst args).within tb = true := by prim_within
    refine sound_bind (sound_sortedE hi) fun _ _ =>
      sound_bind (ownT_sound hL _ _ oa.env hr (fun hs hd => ?_) (Ty.within_tuple.2 fun t ht => ?_)) fun _ _ => hr
    rotate_left
    · simp only [OwnKey.fields, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact hi
      · exact closure_within hC ho
    obtain ⟨s, hs', hsite, hΓ⟩ := ho
    obtain ⟨⟨site, Γ⟩, env⟩ := oa
    simp only at hsite hΓ hs hd ⊢
    subst hsite hΓ
    exact (hany rfl).2 name _ _ _ _ hn s hs' hs hd
  | .spec, _, _, hw | .service, _, _, hw | .anyService, _, _, hw | .machine, _, _, hw | .timers, _, _, hw | .noTimers, _, _, hw | .lateByAtMost, _, _, hw
  | .unbounded, _, _, hw | .reaction, _, _, hw
  | .external, _, _, hw | .topic, _, _, hw | .declareCommand, _, _, hw | .declareQuery, _, _, hw | .declareOwnCommand, _, _, hw
  | .declareOwnQuery, _, _, hw | .declareTopic, _, _, hw | .declareExternalCommand, _, _, hw
  | .declareExternalQuery, _, _, hw | .subscribe, _, _, hw | .model, _, _, hw | .scope, _, _, hw | .bounds, _, _, hw | .values, _, _, hw | .valuesFor, _, _, hw | .explore, _, _, hw | .search, _, _, hw
  | .commandInput, _, _, hw | .queryInput, _, _, hw | .topicInput, _, _, hw | .externalCommandInput, _, _, hw | .externalQueryInput, _, _, hw | .budgets, _, _, hw | .bound, _, _, hw | .instancesBound, _, _, hw | .deadline, _, _, hw => exact reportable_one ⟨rfl, rfl⟩
  | .outside, _, _, _ => intro _ _ _; trivial
  | .rule, _, _, hw => intro _ _ _; exact ⟨by prim_within, fun _ => Layout.HasWith_dsl.2 trivial⟩

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite}

theorem handleCall_sound {G Γ ps : List Ty} {r : Ty} (gs : GlobalEncodings L G) (σ : Codes L Γ) (f : Expr T G Γ (.fn ps r))
    (args : Exprs T G Γ ps) {h : HandleSite} (hh : handleAt f args = some h) (hok : HandleOk ds H h)
    (hargs : Sound tb (fun p => CodesOk tb L P ds H ps p.1) (encodes L gs args σ)) :
    Sound tb (fun p => CodeOk tb L P ds H r p.1) (encode L gs (.call f args) σ) := by
  unfold handleAt at hh
  split at hh
  · rename_i p ts hp pl args
    cases p <;> try (simp [handleOf] at hh; done)
    case externalCommand =>
      obtain ⟨a, b, c, rfl⟩ : ∃ a b c, ts = [a, b, c] := by
        match ts, ok_length hp with | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
      simp only [handleOf, Option.some.injEq] at hh
      subst hh
      cases args
      simp only [encode, encodes, primCode, bind, Except.bind, pure, Except.pure] at hargs ⊢
      exact hok.2 rfl
    case externalQuery =>
      obtain ⟨a, b, rfl⟩ : ∃ a b, ts = [a, b] := by
        match ts, ok_length hp with | [a, b], _ => exact ⟨a, b, rfl⟩
      simp only [handleOf, Option.some.injEq] at hh
      subst hh
      simp only [encode] at hargs ⊢
      simp only [primCode, bind, Except.bind, pure, Except.pure] at hargs ⊢
      revert hargs
      generalize encodes L gs args σ = X
      intro hargs
      cases X with
      | error => exact hargs
      | ok v => exact ⟨hok.2 rfl, hargs.1⟩
    case command =>
      obtain ⟨a, b, c, d, k, rfl⟩ : ∃ a b c d k, ts = [a, b, c, d, k] := by
        match ts, ok_length hp with | [a, b, c, d, k], _ => exact ⟨a, b, c, d, k, rfl⟩
      simp only [handleOf, Option.some.injEq] at hh
      subst hh
      simp only [encode] at hargs ⊢
      simp only [primCode, bind, Except.bind, pure, Except.pure] at hargs ⊢
      revert hargs
      generalize encodes L gs args σ = X
      intro hargs
      cases X with
      | error => exact hargs
      | ok v => exact hok.1
    case query =>
      obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, ts = [a, b, c, d] := by
        match ts, ok_length hp with | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
      simp only [handleOf, Option.some.injEq] at hh
      subst hh
      simp only [encode] at hargs ⊢
      simp only [primCode, bind, Except.bind, pure, Except.pure] at hargs ⊢
      revert hargs
      generalize encodes L gs args σ = X
      intro hargs
      cases X with
      | error => exact hargs
      | ok v => exact hok.1
    case ownCommand =>
      obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, ts = [a, b, c, d] := by
        match ts, ok_length hp with | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
      simp only [handleOf, Option.some.injEq] at hh
      subst hh
      simp only [encode] at hargs ⊢
      simp only [primCode, bind, Except.bind, pure, Except.pure] at hargs ⊢
      revert hargs
      generalize encodes L gs args σ = X
      intro hargs
      cases X with
      | error => exact hargs
      | ok v => exact hok.1
    case ownQuery =>
      obtain ⟨a, b, c, rfl⟩ : ∃ a b c, ts = [a, b, c] := by
        match ts, ok_length hp with | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
      simp only [handleOf, Option.some.injEq] at hh
      subst hh
      simp only [encode] at hargs ⊢
      simp only [primCode, bind, Except.bind, pure, Except.pure] at hargs ⊢
      revert hargs
      generalize encodes L gs args σ = X
      intro hargs
      cases X with
      | error => exact hargs
      | ok v => exact hok.1
  · simp at hh

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite}

theorem lacks_of_avail {t : Ty} (ha : Avail tb L T t) (hn : L.find? t = none) (hf : L.Has T t → (L.find? t).isSome = true) :
    (lacks T t).isLayout = false ∧ (lacks T t).within tb = true := by
  refine ⟨?_, within_lacks ha.within⟩
  cases hg : (lacks T t).isLayout with
  | false => rfl
  | true => have := hf (ha (lacks_gap hg)); simp [hn] at this

theorem ExprAt.tys_head {G Γ : List Ty} {t : Ty} (e : Expr T G Γ t) : t ∈ ExprAt.tys e := by
  cases e <;> simp [ExprAt.tys]

theorem ExprsAt.mem_tys {G Γ : List Ty} : {ts : List Ty} → (es : Exprs T G Γ ts) → ∀ t ∈ ts, t ∈ ExprsAt.tys es
  | _, .nil, _, h => nomatch h
  | _, .cons e es, t, h => by
    cases h with
    | head => simp [ExprsAt.tys, ExprAt.tys_head]
    | tail _ h => simp [ExprsAt.tys, ExprsAt.mem_tys es t h]

theorem codeOk_ite {r : Ty} {m : Term .bool} {a b c : Code L r} (h : Code.ite? r m a b = some c) (ha : CodeOk tb L P ds H r a) :
    CodeOk tb L P ds H r c := by
  simp only [Code.ite?, Option.bind_eq_bind] at h
  cases hx : Code.sorted? r a with
  | none => simp [hx] at h
  | some x =>
    cases hy : Code.sorted? r b with
    | none => simp [hx, hy] at h
    | some y =>
      simp only [hx, hy, Option.bind_some] at h
      exact codeOk_ofSorted? h (avail_of_sorted? hx ha)

variable {G : List Ty} (D : Defs T G) (gs : GlobalEncodings L G)

def GlobsOk (tb : Nat) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite) {G : List Ty}
    (D : Defs T G) (gs : GlobalEncodings L G) (is : List (AnyVar G)) : Prop :=
  ∀ {u : Ty} (w : Var G u), ⟨u, w⟩ ∈ is →
    (∀ h ∈ D.usesAt handlesC w, HandleOk ds H h) ∧ (∀ x ∈ D.usesAt sendsC w, x.Covered L P H) ∧
    ∀ H' : List HandleSite, (∀ h ∈ H', h ∈ H) → (∀ h ∈ D.usesAt handlesC w, h ∈ H') →
      Sound tb (fun p => CodeOk tb L P ds H' u p.1) (w.enc gs)

theorem sendAt_prim {Γ ps : List Ty} {r : Ty} {f : Expr T G Γ (.fn ps r)} {args : Exprs T G Γ ps} {w : SendSite}
    (h : sendAt D f args = some w) : sendPrim f = true ∧
      w = ⟨(args.globalCallAt? 0).map fun x => D.usesAt handlesC x.2, args.closeSiteAt? 2⟩ := by
  unfold sendAt at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

theorem globalCall_code {Γ : List Ty} {t : Ty} (σ : Codes L Γ) (n : Expr T G Γ t) {i : AnyVar G}
    (hi : n.globalCall? = some i) (hg : GlobsOk tb L P ds H D gs n.globals) (ha : Avail tb L T t) :
    Sound tb (fun p => CodeOk tb L P ds (D.usesAt handlesC i.2) t p.1) (encode L gs n σ) := by
  unfold ExprAt.globalCall? at hi
  split at hi
  · rename_i v
    cases hi
    have h := hg v (by simp [ExprAt.globals])
    simp only [encode, encodes]
    refine sound_bind (sound_bothE (q := fun _ => True)
      (h.2.2 _ (fun x hx => (h.1 x hx).1) fun _ hx => hx) trivial) fun ⟨⟨sf, c1⟩, _⟩ ⟨hf, _⟩ => ?_
    exact sound_bind (hf _ trivial ha) fun _ hr => hr
  · cases hi

theorem closeSite_code {Γ : List Ty} {u : Ty} (σ : Codes L Γ) (oa : Expr T G Γ (.dsl .closure [u])) {s : SiteId}
    (hs : oa.closeSite? = some s) : ∀ p, encode L gs oa σ = .ok p → (show ClosureCode from p.1).key.site = s := by
  unfold ExprAt.closeSite? at hs
  split at hs
  · rename_i heq1 heq2
    cases hs
    simp only [Ty.dsl.injEq, List.cons.injEq, and_true, true_and] at heq1
    subst heq1
    cases heq2
    intro p hp
    simp only [encode, bind, Except.bind, pure, Except.pure] at hp
    split at hp
    · cases hp
    · rename_i x _
      obtain ⟨ss, c⟩ := x
      cases hn : Codes.sorted? _ ss <;> simp [need, hn] at hp
      subst hp; rfl
  · cases hs

theorem sitesOf_filter {P : List (AnySite T)} {t : Ty} {x : (Γ : List Ty) × StructureFreeSite T Γ t} (hx : x ∈ sitesOf P t)
    (s : SiteId) (he : x.2.site = s) : x ∈ sitesOf (P.filter (·.source.site == s)) t :=
  mem_sitesOf.2 (List.mem_filter.2 ⟨mem_sitesOf.1 hx, by simpa using he⟩)

theorem encodes_cons_ok {Γ ts : List Ty} {t : Ty} {e : Expr T G Γ t} {es : Exprs T G Γ ts} {σ : Codes L Γ}
    {x : Codes L (t :: ts) × Term .bool} (h : encodes L gs (.cons e es) σ = .ok x) :
    ∃ a b, encode L gs e σ = .ok a ∧ encodes L gs es σ = .ok b ∧ x.1 = (a.1, b.1) := by
  simp only [encodes] at h
  obtain ⟨⟨a, b⟩, hab, h⟩ := bind_ok.1 h
  obtain ⟨ha, hb⟩ := bothE_ok.1 hab
  cases h
  exact ⟨a, b, ha, hb, rfl⟩

theorem sound_and_ok {α : Type} {p q : α → Prop} {x : Except EncodeGaps α} (hp : Sound tb p x) (hq : ∀ a, x = .ok a → q a) :
    Sound tb (fun a => p a ∧ q a) x := by
  cases x with
  | error => exact hp
  | ok a => exact ⟨hp, hq a rfl⟩

theorem sendCall_sound (hC : Covers tb L P ds) {Γ ps : List Ty} {r : Ty} (σ : Codes L Γ) (f : Expr T G Γ (.fn ps r))
    (args : Exprs T G Γ ps) {w : SendSite} (hsa : sendAt D f args = some w) (hw : w.Covered L P H)
    (hg : GlobsOk tb L P ds H D gs args.globals) (htys : ∀ u ∈ ExprsAt.tys args, Avail tb L T u)
    (hargs : Sound tb (fun p => CodesOk tb L P ds H ps p.1) (encodes L gs args σ)) (hr : Avail tb L T r) :
    Sound tb (fun p => CodeOk tb L P ds H r p.1) (encode L gs (.call f args) σ) := by
  have hL := hC.sorted
  obtain ⟨hsp, rfl⟩ := sendAt_prim D hsa
  unfold sendPrim at hsp
  split at hsp
  · rename_i p ts hp _
    cases p <;> simp only [Prim.sends, Bool.false_eq_true] at hsp
    case requestCommand =>
      rcases args with _ | ⟨n, _ | ⟨i, _ | ⟨oa, _ | ⟨_, _⟩⟩⟩⟩
      simp only [ExprsAt.globalCallAt?, ExprsAt.closeSiteAt?] at hw
      simp only [encode, primCode]
      refine sound_bind (sound_bothE (p := (· = _)) rfl (sound_and_ok hargs fun a h => h))
        fun ⟨_, ⟨ss, c2⟩⟩ ⟨hf, hss, heq⟩ => ?_
      subst hf
      obtain ⟨name, payload, oaC, ⟨⟩⟩ := ss
      obtain ⟨an, b1, hn_eq, hb1, he1⟩ := encodes_cons_ok gs heq
      obtain ⟨_, b2, _, hb2, he2⟩ := encodes_cons_ok gs hb1
      obtain ⟨ao, _, ho_eq, _, he3⟩ := encodes_cons_ok gs hb2
      rw [he2, he3] at he1
      have hname : name = an.1 := congrArg Prod.fst he1
      have hoa : oaC = ao.1 := congrArg (fun x => x.2.2.1) he1
      obtain ⟨hn, -, ho, -⟩ := hss
      have hΓw := closure_within hC ho
      have hiw : ((Ty.param 2).inst ts).within tb = true := (htys _ (by simp [ExprsAt.tys, ExprAt.tys_head])).within
      obtain ⟨s, hs', hsite, hΓ⟩ := ho
      have hsIn : s ∈ sitesOf (SendSite.sitesIn
          ⟨Option.map (fun x => D.usesAt handlesC x.2) n.globalCall?, oa.closeSite?⟩ P) _ := by
        cases hcs : oa.closeSite? with
        | none => simpa [SendSite.sitesIn, hcs] using hs'
        | some sid =>
          simp only [SendSite.sitesIn]
          refine sitesOf_filter hs' sid (hsite.trans ?_)
          rw [hoa]
          exact closeSite_code gs σ oa hcs ao ho_eq
      refine sound_bind (p := fun x => CodeOk tb L P ds H (Ty.inst ts Prim.requestCommand.sig.ret) x.1) (sound_placed <| sound_bind (sound_sortedE hiw) fun _ _ =>
        sound_bind (ownT_sound hL _ _ oaC.env hr (fun hs hd => ?_)
          (Ty.within_tuple.2 fun t ht => by
            simp only [OwnKey.fields, List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl
            · exact hiw
            · exact hΓw)) fun _ _ => hr)
        fun _ h => h
      obtain ⟨⟨site, Γ⟩, env⟩ := oaC
      simp only at hsite hΓ hs hd ⊢
      subst hsite hΓ
      refine hw.1 name ((Ty.param 0).inst ts) _ _ _ ?_ s hsIn hs hd
      cases hgc : n.globalCall? with
      | none => simp only [SendSite.handlesIn, Option.map_none]; exact hn
      | some k =>
        have h1 := globalCall_code D gs σ n hgc (fun w hw => hg w (List.mem_append_left _ hw))
          (htys _ (List.mem_append_left _ (ExprAt.tys_head n)))
        rw [hn_eq] at h1
        simp only [SendSite.handlesIn, Option.map_some]
        rw [hname]
        exact h1
    case requestQuery =>
      rcases args with _ | ⟨n, _ | ⟨i, _ | ⟨oa, _ | ⟨_, _⟩⟩⟩⟩
      simp only [ExprsAt.globalCallAt?, ExprsAt.closeSiteAt?] at hw
      simp only [encode, primCode]
      refine sound_bind (sound_bothE (p := (· = _)) rfl (sound_and_ok hargs fun a h => h))
        fun ⟨_, ⟨ss, c2⟩⟩ ⟨hf, hss, heq⟩ => ?_
      subst hf
      obtain ⟨name, payload, oaC, ⟨⟩⟩ := ss
      obtain ⟨an, b1, hn_eq, hb1, he1⟩ := encodes_cons_ok gs heq
      obtain ⟨_, b2, _, hb2, he2⟩ := encodes_cons_ok gs hb1
      obtain ⟨ao, _, ho_eq, _, he3⟩ := encodes_cons_ok gs hb2
      rw [he2, he3] at he1
      have hname : name = an.1 := congrArg Prod.fst he1
      have hoa : oaC = ao.1 := congrArg (fun x => x.2.2.1) he1
      obtain ⟨hn, -, ho, -⟩ := hss
      have hΓw := closure_within hC ho
      have hiw : ((Ty.param 2).inst ts).within tb = true := (htys _ (by simp [ExprsAt.tys, ExprAt.tys_head])).within
      obtain ⟨s, hs', hsite, hΓ⟩ := ho
      have hsIn : s ∈ sitesOf (SendSite.sitesIn
          ⟨Option.map (fun x => D.usesAt handlesC x.2) n.globalCall?, oa.closeSite?⟩ P) _ := by
        cases hcs : oa.closeSite? with
        | none => simpa [SendSite.sitesIn, hcs] using hs'
        | some sid =>
          simp only [SendSite.sitesIn]
          refine sitesOf_filter hs' sid (hsite.trans ?_)
          rw [hoa]
          exact closeSite_code gs σ oa hcs ao ho_eq
      refine sound_bind (p := fun x => CodeOk tb L P ds H (Ty.inst ts Prim.requestQuery.sig.ret) x.1) (sound_placed <| sound_bind (sound_sortedE hiw) fun _ _ =>
        sound_bind (ownT_sound hL _ _ oaC.env hr (fun hs hd => ?_)
          (Ty.within_tuple.2 fun t ht => by
            simp only [OwnKey.fields, List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl
            · exact hiw
            · exact hΓw)) fun _ _ => hr)
        fun _ h => h
      obtain ⟨⟨site, Γ⟩, env⟩ := oaC
      simp only at hsite hΓ hs hd ⊢
      subst hsite hΓ
      refine hw.2 name ((Ty.param 0).inst ts) _ _ _ ?_ s hsIn hs hd
      cases hgc : n.globalCall? with
      | none => simp only [SendSite.handlesIn, Option.map_none]; exact hn
      | some k =>
        have h1 := globalCall_code D gs σ n hgc (fun w hw => hg w (List.mem_append_left _ hw))
          (htys _ (List.mem_append_left _ (ExprAt.tys_head n)))
        rw [hn_eq] at h1
        simp only [SendSite.handlesIn, Option.map_some]
        rw [hname]
        exact h1
  · cases hsp

structure NodesOk (tb : Nat) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite)
    {G : List Ty} (D : Defs T G) (gs : GlobalEncodings L G) (c : {α : Type} → Visit T G α → List α) : Prop where
  tys : ∀ u ∈ c tysV, Avail tb L T u
  sites : ∀ s ∈ c (sitesV D), s ∈ P
  handles : ∀ h ∈ c handlesV, HandleOk ds H h
  sends : ∀ x ∈ c (sendsV D), x.Covered L P H
  globs : GlobsOk tb L P ds H D gs (c globalsV)

theorem NodesOk.mono {D : Defs T G} {gs : GlobalEncodings L G} {c c' : {α : Type} → Visit T G α → List α} (h : NodesOk tb L P ds H D gs c)
    (hs : ∀ {α : Type} (v : Visit T G α), ∀ x ∈ c' v, x ∈ c v) : NodesOk tb L P ds H D gs c' :=
  ⟨fun u hu => h.tys u (hs _ u hu), fun x hx => h.sites x (hs _ x hx), fun x hx => h.handles x (hs _ x hx),
    fun x hx => h.sends x (hs _ x hx), fun w hw => h.globs w (hs _ _ hw)⟩

theorem NodesOk.own {Γ : List Ty} {t : Ty} {e : Expr T G Γ t} (h : NodesOk tb L P ds H D gs (ExprAt.collect · e)) :
    Avail tb L T t :=
  h.tys t (ExprAt.tys_eq_collect e ▸ ExprAt.tys_head e)

mutual
theorem encode_sound (hC : Covers tb L P ds) : {Γ : List Ty} → {t : Ty} → (e : Expr T G Γ t) → (σ : Codes L Γ) → CodesOk tb L P ds H Γ σ →
    NodesOk tb L P ds H D gs (ExprAt.collect · e) → Sound tb (fun p => CodeOk tb L P ds H t p.1) (encode L gs e σ)
  | _, _, .int _, _, _, _ => avail_int
  | _, _, .str s, _, _, _ => avail_str
  | _, _, .bool _, _, _, _ => avail_bool
  | _, _, .var v, σ, hσ, _ => codeOk_var v σ hσ
  | _, _, .global v, _, _, hU =>
    have h := hU.globs v (by simp)
    h.2.2 H (fun _ hx => hx) fun x hx => (h.1 x hx).1
  | _, _, .ctor v es _, σ, hσ, hU => by
    simp only [encode]
    refine sound_placed ?_
    refine sound_bind (encodes_sound hC es σ hσ (hU.mono fun _ _ hx => by simp [hx]))
      fun _ _ => sound_bind (sound_need_unencodable
        (Ty.within_tuple.2 (TypeDecl.altsAt_within hU.own.within _ (List.get_mem _ _)))) fun _ _ => ?_
    exact sound_bind (adtCtor_sound (hU.tys _ (by simp)) _ _) fun _ _ => hU.tys _ (by simp)
  | _, _, @ExprAt.field _ _ _ _ i args ft _ k _ e _, σ, hσ, hU => by
    simp only [encode]
    refine sound_placed ?_
    refine sound_bind (encode_sound hC e σ hσ (hU.mono fun _ _ hx => by simp [hx]))
      fun ⟨x, c⟩ hx => ?_
    simp only
    split
    · exact sound_bind (sound_need_unencodable hU.own.within) fun _ hc =>
        codeOk_ofSorted? (hc) (hU.tys _ (by simp))
    · rename_i hn; exact reportable_one <| lacks_of_avail hx hn fun h => (Layout.HasWith_adt.1 h).2
  | _, _, @ExprAt.index _ _ _ _ ts e k _, σ, hσ, hU => by
    simp only [encode]
    refine sound_placed ?_
    refine sound_bind (encode_sound hC e σ hσ (hU.mono fun _ _ hx => by simp [hx]))
      fun ⟨x, c⟩ hx => ?_
    exact sound_bind (foundOf_sound hC.sorted hx fun g => by simp only [Layout.HasWith] at g; exact g.2) fun _ _ =>
      sound_bind (sound_need_unencodable hU.own.within) fun _ hc => codeOk_ofSorted? (hc) (hU.tys _ (by simp))
  | _, _, @ExprAt.update _ _ _ _ i args fs _ e p _, σ, hσ, hU => by
    simp only [encode]
    refine sound_placed ?_
    refine sound_bind (encode_sound hC e σ hσ (hU.mono fun _ _ hx => by simp [hx]))
      fun ⟨x, c⟩ hx => ?_
    simp only
    split
    · exact sound_bind (encodePatch_sound hC p σ hσ (hU.mono fun _ _ hx => by simp [hx])
        _ _ 0) fun _ _ => hU.tys _ (by simp)
    · rename_i hn; exact reportable_one <| lacks_of_avail hx hn fun h => (Layout.HasWith_adt.1 h).2
  | _, r, .call f args, σ, hσ, hU => by
    have hargs := encodes_sound hC args σ hσ (hU.mono fun _ _ hx => by simp [hx])
    cases hha : handleAt f args with
    | some h =>
      exact handleCall_sound gs σ f args hha (hU.handles h (by simp [hha])) hargs
    | none =>
      cases hsa : sendAt D f args with
      | some w =>
        exact sendCall_sound D gs hC σ f args hsa (hU.sends w (by simp [hsa]))
          (fun w hw => hU.globs w (by simp [← ExprsAt.globals_eq_collect, hw]))
          (fun u hu => hU.tys u (by simp [← ExprsAt.tys_eq_collect, hu])) hargs
          (hU.tys r (by simp))
      | none =>
        simp only [encode]
        refine sound_bind (sound_bothE (encode_sound hC f σ hσ ⟨fun u hu => hU.tys u (by simp [hu]),
          fun s h => hU.sites s (by simp [h]), fun h hm => hU.handles h (by simp [hha, hm]),
          fun x hx => hU.sends x (by simp [sendPrim_of_sendAt hsa, hx]), fun w hw => hU.globs w (by simp [hw])⟩)
          hargs) fun ⟨⟨sf, c1⟩, ⟨ss, c2⟩⟩ ⟨hf, hss⟩ => ?_
        exact sound_bind (hf _ (codesOk_share _ _ hss) (hU.tys r (by simp))) fun _ hr => hr
  | _, _, .lam body, σ, hσ, hU => by
    simp only [encode]
    intro xs hxs _
    exact encode_sound hC body _ (codesOk_append xs σ hxs hσ) (hU.mono fun _ _ hx => by simp [hx])
  | _, _, .let_ e body, σ, hσ, hU => by
    simp only [encode]
    refine sound_bind (encode_sound hC e σ hσ (hU.mono fun _ _ hx => by simp [hx]))
      fun ⟨x, c⟩ hx => ?_
    exact sound_bind (encode_sound hC body _ ⟨codeOk_share _ _ hx, hσ⟩ (hU.mono fun _ _ hx => by simp [hx])) fun _ hr => hr
  | _, _, .case e cs _ _, σ, hσ, hU => by
    simp only [encode]
    refine sound_placed ?_
    refine sound_bind (encode_sound hC e σ hσ (hU.mono fun _ _ hx => by simp [hx]))
      fun ⟨x, c⟩ hx => ?_
    have hcs := encodeClauses_sound hC cs σ hσ _ (codeOk_share _ _ hx) (hU.mono fun _ _ hx => by simp [hx])
    rw [encodeClauses_case (cs := cs) (h := rfl)] at hcs
    exact sound_bind (sound_of_some hcs) fun ⟨_, _⟩ hr => hr
  | _, _, .list items _, σ, hσ, hU => by
    simp only [encode]
    refine sound_placed ?_
    refine sound_bind (encodeItems_sound hC items σ hσ (hU.mono fun _ _ hx => by simp [hx]))
      fun ⟨ss, c⟩ _ => sound_bind (sound_mapM ss fun _ _ => sound_mono
        (sound_sortedE (by simpa using hU.own.within)) fun _ _ => trivial) fun _ _ => ?_
    exact sound_bind (listOf_sound hC.sorted _ (hU.tys _ (by simp))) fun _ _ => hU.tys _ (by simp)
  | _, _, .tuple es _, σ, hσ, hU => by
    simp only [encode]
    refine sound_placed ?_
    refine sound_bind (encodes_sound hC es σ hσ (hU.mono fun _ _ hx => by simp [hx]))
      fun _ _ => sound_bind (sound_need_unencodable hU.own.within) fun _ _ => ?_
    exact sound_bind (foundOf_sound hC.sorted (hU.tys _ (by simp)) fun h => by simp only [Layout.HasWith] at h; exact h.2) fun _ _ =>
      hU.tys _ (by simp)
  | _, _, .bin op l r _, σ, hσ, hU => by
    simp only [encode]
    refine sound_placed ?_
    refine sound_bind (sound_bothE (encode_sound hC l σ hσ (hU.mono fun _ _ hx => by simp [hx]))
      (encode_sound hC r σ hσ (hU.mono fun _ _ hx => by simp [hx])))
      fun ⟨⟨x, _⟩, ⟨y, _⟩⟩ ⟨hx, _⟩ => ?_
    have hl : NodesOk tb L P ds H D gs (ExprAt.collect · l) := hU.mono fun _ _ hx => by simp [hx]
    exact sound_bind (encodeBin_sound hC.sorted op x y hx hl.own.within (hU.tys _ (by simp))) fun _ hr => hr
  | _, _, .not e, σ, hσ, hU => by
    simp only [encode]
    exact sound_bind (encode_sound hC e σ hσ (hU.mono fun _ _ hx => by simp [hx]))
      fun _ _ => avail_bool
  | _, _, .neg e, σ, hσ, hU => by
    simp only [encode]
    exact sound_bind (encode_sound hC e σ hσ (hU.mono fun _ _ hx => by simp [hx]))
      fun _ _ => avail_int
  | _, _, .prim p args hp pl, _, _, hU => by
    simp only [encode]
    refine sound_placed ?_
    have hany : p.sends = true → (⟨none, none⟩ : SendSite).Covered L P H := fun hp' =>
      hU.sends _ (by simp [hp'])
    exact sound_bind (primCode_sound hC p pl.lit args hp (fun x hx => hU.handles x (by simp_all)) hany hU.own.within)
      fun _ hc => codeOk_placed hc
  | _, _, @ExprAt.close _ _ _ _ Γ' t' site env hΓ' hF ht' body, σ, hσ, hU => by
    simp only [encode]
    refine sound_placed ?_
    refine sound_bind (encodes_sound hC env σ hσ (hU.mono fun _ _ hx => by simp [hx]))
      fun _ _ => sound_bind (sound_need_unencodable (Ty.within_tuple.2 fun u hu =>
        (hU.tys u (by simp [← ExprsAt.tys_eq_collect, ExprsAt.mem_tys env u hu])).within)) fun _ _ => ?_
    exact ⟨⟨_, ⟨⟨site, G, D, hΓ', hF, body⟩, ht'⟩⟩, mem_sitesOf.2 (hU.sites _ (by simp)), rfl, rfl⟩
  | _, _, .closeRequest .., _, _, _ => reportable_one ⟨rfl, rfl⟩
theorem encodes_sound (hC : Covers tb L P ds) : {Γ : List Ty} → {ts : List Ty} → (es : Exprs T G Γ ts) → (σ : Codes L Γ) →
    CodesOk tb L P ds H Γ σ → NodesOk tb L P ds H D gs (ExprsAt.collect · es) → Sound tb (fun p => CodesOk tb L P ds H ts p.1) (encodes L gs es σ)
  | _, _, .nil, _, _, _ => trivial
  | _, _, .cons e es, σ, hσ, hU => by
    simp only [encodes]
    exact sound_bind (sound_bothE (encode_sound hC e σ hσ (hU.mono fun _ _ hx => by simp [hx]))
      (encodes_sound hC es σ hσ (hU.mono fun _ _ hx => by simp [hx]))) fun _ h => ⟨h.1, h.2⟩
theorem encodeItems_sound (hC : Covers tb L P ds) : {Γ : List Ty} → {t : Ty} → (es : Items T G Γ t) → (σ : Codes L Γ) →
    CodesOk tb L P ds H Γ σ → NodesOk tb L P ds H D gs (ItemsAt.collect · es) → Sound tb (fun _ => True) (encodeItems L gs es σ)
  | _, _, .nil, _, _, _ => trivial
  | _, _, .cons e es, σ, hσ, hU => by
    simp only [encodeItems]
    exact sound_bind (sound_bothE (encode_sound hC e σ hσ (hU.mono fun _ _ hx => by simp [hx]))
      (encodeItems_sound hC es σ hσ (hU.mono fun _ _ hx => by simp [hx]))) fun _ _ => trivial
theorem encodePatch_sound (hC : Covers tb L P ds) : {Γ : List Ty} → {ts : List Ty} → (p : Patch T G Γ ts) → (σ : Codes L Γ) →
    CodesOk tb L P ds H Γ σ → NodesOk tb L P ds H D gs (PatchAt.collect · p) → (d : Nat) → (x : Term (.dt d)) → (j : Nat) →
    Sound tb (fun _ => True) (encodePatch L gs p σ d x j)
  | _, _, .nil, _, _, _, _, _, _ => trivial
  | _, _, .keep rest, σ, hσ, hU, d, x, j => by
    simp only [encodePatch]
    exact sound_bind (encodePatch_sound hC rest σ hσ (hU.mono fun _ _ hx => by simp [hx]) d x _)
      fun _ _ => trivial
  | _, _, .set e rest, σ, hσ, hU, d, x, j => by
    simp only [encodePatch]
    have he : NodesOk tb L P ds H D gs (ExprAt.collect · e) := hU.mono fun _ _ hx => by simp [hx]
    exact sound_bind (sound_bothE (p := fun _ => True) (q := fun _ => True)
      (sound_bind (encode_sound hC e σ hσ he) fun _ _ => sound_bind (sound_sortedE he.own.within) fun _ _ => trivial)
      (encodePatch_sound hC rest σ hσ (hU.mono fun _ _ hx => by simp [hx]) d x _)) fun _ _ => trivial
theorem encodeClauses_sound (hC : Covers tb L P ds) : {Γ : List Ty} → {t r : Ty} → {sh : List Shape} → {ne : Bool} → (cs : Clauses T G Γ t r sh ne) →
    (σ : Codes L Γ) → CodesOk tb L P ds H Γ σ → (s : Code L t) → CodeOk tb L P ds H t s →
    NodesOk tb L P ds H D gs (ClausesAt.collect · cs) → Sound tb (fun o => ∀ p, o = some p → CodeOk tb L P ds H r p.1) (encodeClauses L gs cs σ s)
  | _, _, _, _, _, .nil, _, _, _, _, _ => fun _ h => nomatch h
  | _, _, r, _, _, .cons p body rest, σ, hσ, s, hs0, hU => by
    simp only [encodeClauses]
    have hbd : NodesOk tb L P ds H D gs (ExprAt.collect · body) := hU.mono fun _ _ hx => by simp [hx]
    refine sound_bind (sound_bothE (p := fun x => CodeOk tb L P ds H r x.2.1) ?hA
      (encodeClauses_sound hC rest σ hσ s hs0 (hU.mono fun _ _ hx => by simp [hx])))
      fun ⟨⟨m, vb, cb⟩, o⟩ ⟨hb, _⟩ => ?_
    case hA =>
      exact sound_bind (encodePat_sound hC.sorted p s hs0) fun ⟨m, δ⟩ hδ =>
        sound_bind (encode_sound hC body _ (codesOk_append _ σ hδ hσ) hbd) fun _ hb => hb
    cases o with
    | none => intro p hp; cases hp; exact hb
    | some q =>
      exact sound_bind (sound_need_unencodable hbd.own.within) fun c hc => fun p hp => by cases hp; exact codeOk_ite hc hb
  | _, _, r, _, _, .guarded p g body rest, σ, hσ, s, hs0, hU => by
    simp only [encodeClauses]
    have hbd : NodesOk tb L P ds H D gs (ExprAt.collect · body) := hU.mono fun _ _ hx => by simp [hx]
    refine sound_bind (sound_bothE (p := fun x => CodeOk tb L P ds H r x.2.2.1) ?hA
      (encodeClauses_sound hC rest σ hσ s hs0 (hU.mono fun _ _ hx => by simp [hx])))
      fun ⟨⟨m, (vg, cg), (vb, cb)⟩, o⟩ ⟨hb, _⟩ => ?_
    case hA =>
      exact sound_bind (encodePat_sound hC.sorted p s hs0) fun ⟨m, δ⟩ hδ =>
        sound_bind (sound_bothE
          (encode_sound hC g _ (codesOk_append _ σ hδ hσ) (hU.mono fun _ _ hx => by simp [hx]))
          (encode_sound hC body _ (codesOk_append _ σ hδ hσ) hbd)) fun _ hb => hb.2
    cases o with
    | none => intro p hp; cases hp; exact hb
    | some q =>
      exact sound_bind (sound_need_unencodable hbd.own.within) fun c hc => fun p hp => by cases hp; exact codeOk_ite hc hb
end

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite}

theorem Defs.encode_sound (hC : Covers tb L P ds) : {G : List Ty} → (defs : Defs T G) → {t : Ty} → {K : List HandleSite} →
    (v : Var G t) → (∀ u ∈ defs.usesAt tysC v, Avail tb L T u) → (∀ s ∈ defs.usesAt sitesC v, s ∈ P) →
    (∀ h ∈ defs.usesAt handlesC v, HandleOk ds K h) → (∀ x ∈ defs.usesAt sendsC v, x.Covered L P K) →
    Sound tb (fun p => CodeOk tb L P ds K t p.1) (v.enc (defs.encode L))
  | _ :: _, .snoc defs u0 body, _, _, .here, ht, hs, hh, hw => by
    simp only [Defs.usesAt, Defs.uses, Var.entry_here, ExprAt.usesWith, tysC, sitesC, handlesC, sendsC,
      ExprAt.tys_eq_collect, ExprAt.sites_eq_collect, ExprAt.handles_eq_collect, ExprAt.sends_eq_collect,
      ExprAt.globals_eq_collect] at ht hs hh hw
    rw [show Var.here.enc (Defs.encode L (defs.snoc u0 body)) = Smt.encode L (defs.encode L) body () from rfl]
    exact Tazuna.Smt.encode_sound defs (defs.encode L) hC body () trivial
      ⟨fun u hu => ht u (List.mem_append_left _ hu),
      fun s h => hs s (List.mem_append_left _ h), fun h hm => hh h (List.mem_append_left _ hm),
      fun x hx => hw x (List.mem_append_left _ hx),
      fun w hi => ⟨fun h hm => hh h (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, hm⟩)),
        fun x hx => hw x (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, hx⟩)),
        fun _ hsub hin => Defs.encode_sound hC defs w
          (fun u h => ht u (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, h⟩)))
          (fun s h => hs s (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, h⟩)))
          (fun h hm => ⟨hin h hm, (hh h (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, hm⟩))).2⟩)
          (fun x hx => SendSite.Covered.mono (hw x (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, hx⟩))) (fun _ h => h) hsub)⟩⟩
  | _ :: _, .snoc defs _ _, _, _, .there v, ht, hs, hh, hw => by
    simp only [Defs.usesAt, Defs.uses, Var.entry_there] at ht hs hh hw
    exact Defs.encode_sound hC defs v ht hs hh hw

def UsesOk (tb : Nat) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite) {G Γ : List Ty}
    {t : Ty} (D : Defs T G) (e : Expr T G Γ t) : Prop :=
  (∀ u ∈ e.uses tysC D, Avail tb L T u) ∧ (∀ x ∈ e.uses sitesC D, x ∈ P) ∧ (∀ h ∈ e.uses handlesC D, HandleOk ds H h)

theorem globs_of_uses (hC : Covers tb L P ds) {G Γ : List Ty} {t : Ty} {D : Defs T G} {e : Expr T G Γ t}
    (hu : UsesOk tb L P ds H D e) (hw : ∀ x ∈ e.uses sendsC D, x.Covered L P H) :
    GlobsOk tb L P ds H D (D.encode L) e.globals :=
  fun w hi => ⟨fun h hm => hu.2.2 h (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, hm⟩)),
    fun x hx => hw x (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, hx⟩)),
    fun _ hsub hin => Defs.encode_sound hC D w
      (fun u h => hu.1 u (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, h⟩)))
      (fun s h => hu.2.1 s (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, h⟩)))
      (fun h hm => ⟨hin h hm, (hu.2.2 h (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, hm⟩))).2⟩)
      (fun x hx => SendSite.Covered.mono (hw x (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, hx⟩))) (fun _ h => h) hsub)⟩

end

end Tazuna.Smt
