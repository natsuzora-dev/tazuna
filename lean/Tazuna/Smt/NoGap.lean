import Tazuna.Smt.CheckedState

/-! No layout gap: the expression encoder, run in a layout that covers the program (`Covers`), has a gap only for a
reason that is the spec's (an unencodable construct, a string outside SMT-LIB's), never because the layout
lacks a datatype or a kind of effect. The proof is a logical relation over codes (`CodeOk`), as `encode_agrees`'s: a term code's
type has its datatypes in the layout whenever it has a sort (`Avail`), a function code maps related arguments to a
result with no gap, and a handle's or a kept function's code names what the program declares and writes. Every
lookup the encoder makes is at a type some code or node of the program has, so it succeeds, or the type has no sort
and the gap is the unencodable construct `unsortable`. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- Whether an encoding gap is the layout's, the builder's fault. -/
def EncodeGap.isLayout : EncodeGap → Bool
  | .layout _ => true
  | _ => false

/-- The result is no layout gap, and a value satisfies `p`. -/
def Sound {α : Type} (p : α → Prop) : Except EncodeGap α → Prop
  | .ok a => p a
  | .error r => r.isLayout = false

section
variable {α β : Type} {p : α → Prop} {q : β → Prop}

theorem sound_bind {x : Except EncodeGap α} {f : α → Except EncodeGap β} (hx : Sound p x) (hf : ∀ a, p a → Sound q (f a)) :
    Sound q (x >>= f) := by
  cases x with
  | error r => exact hx
  | ok a => exact hf a hx

theorem sound_bind_ok {x : Except EncodeGap α} {f : α → Except EncodeGap β} {a : α} (hx : x = .ok a) (hf : Sound q (f a)) :
    Sound q (x >>= f) := by
  subst hx; exact hf

theorem sound_map {x : Except EncodeGap α} {f : α → β} (hx : Sound p x) : Sound (fun b => ∃ a, p a ∧ f a = b) (f <$> x) := by
  cases x with
  | error r => exact hx
  | ok a => exact ⟨a, hx, rfl⟩

theorem sound_mono {x : Except EncodeGap α} {p' : α → Prop} (hx : Sound p x) (h : ∀ a, p a → p' a) : Sound p' x := by
  cases x with
  | error r => exact hx
  | ok a => exact h a hx

theorem sound_self {x : Except EncodeGap α} (hx : Sound p x) : Sound (fun a => p a ∧ x = .ok a) x := by
  cases x with
  | error r => exact hx
  | ok a => exact ⟨hx, rfl⟩

theorem sound_need {r : EncodeGap} {o : Option α} (h : o = none → r.isLayout = false) : Sound (fun a => o = some a) (need r o) := by
  cases o with
  | none => exact h rfl
  | some a => rfl

end

section
variable (L : Layout)

/-- The type's datatypes are in the layout whenever it has a sort. -/
def Avail (t : Ty) : Prop := t.sorted = true → L.Has t

end

section
variable {L : Layout}

theorem sorted_of_find (hL : SortedLayout L) {t : Ty} {x : Nat × Nat} (h : L.find? t = some x) : t.sorted = true := by
  simp only [Layout.find?_eq, Option.map_eq_some_iff] at h
  obtain ⟨⟨⟨u, m⟩, j⟩, hfind, -⟩ := h
  have hs := List.find?_some hfind
  have hu := eq_of_same (by simpa using hs)
  subst hu
  exact hL.types _ (List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some hfind))

theorem lacks_gap {t : Ty} (h : (lacks t).isLayout = true) : t.sorted = true := by
  unfold lacks at h; split at h
  · assumption
  · cases h

/-- A lookup whose type is available succeeds or gives the gap of the type having no sort. -/
theorem sound_lacks {α : Type} {t : Ty} {o : Option α} (ha : Avail L t) (hf : L.Has t → o.isSome = true) :
    Sound (fun a => o = some a) (need (lacks t) o) :=
  sound_need fun ho => by
    cases hg : (lacks t).isLayout with
    | false => rfl
    | true => have := hf (ha (lacks_gap hg)); simp [ho] at this

theorem has_of_find (hL : SortedLayout L) {t : Ty} (ha : Avail L t) {x : Nat × Nat} (h : L.find? t = some x) : L.Has t :=
  ha (sorted_of_find hL h)

end

section
variable (L : Layout) (P : List AnySite) (ds : List (String × ExternalDeclaredV)) (H : List HandleSite)

/-- The program writes a kept function of type `t` at the code's site, capturing values of the code's types. -/
def ClosOk (t : Ty) (c : ClosureCode) : Prop := ∃ s ∈ sitesOf P t, s.2.site = c.key.site ∧ s.1 = c.key.Γ

/-- Some external lists the handle in `ds`: its kind, a literal name and its types, as check compares them. -/
def Declares (h : HandleSite) : Prop :=
  ∃ n, h.name = some n ∧ ds.any (fun xd => h.declaredBy n xd.2) = true

/-- What a structure value's code must say: a kept function's names a site of its type, a handle's what an external
declares or a handle the program makes, any other's is a term whose type is available. -/
def DslOk : (k : Dsl) → (a : List Ty) → DslCode L k a → Prop
  | .closure, [t], c => ClosOk P t c
  | .closure, _, _ => True
  | .externalCommand, [i, o, j], n => Declares ds (.externalCommand (some n) i o j)
  | .externalCommand, _, _ => True
  | .externalQuery, [i, o], (n, c) => Declares ds (.externalQuery (some n) i o) ∧ ClosOk P (.fn [i, o] Ty.rules) c
  | .externalQuery, _, _ => True
  | .command, [r, e, c, i, j], n => .command (some n) r e c i j ∈ H
  | .command, _, _ => True
  | .query, [r, c, i, o], n => .query (some n) r c i o ∈ H
  | .query, _, _ => True
  | k, a, _ => Avail L (.dsl k a)

mutual
/-- A code with no gap behind it: a term's type is available, a function maps related arguments to a result with no
gap where the result's type is available, a structure value's code says what `DslOk` asks. -/
def CodeOk : (t : Ty) → Code L t → Prop
  | .fn ps r, f => ∀ xs, CodesOk ps xs → Avail L r → Sound (fun p => CodeOk r p.1) (f xs)
  | .dsl k a, c => DslOk L P ds H k a c
  | .int, _ | .span, _ => Avail L .int
  | .bool, _ => Avail L .bool
  | .str, _ => Avail L .str
  | .point u, _ => Avail L (.point u)
  | .id, _ => Avail L .id
  | .param i, _ => Avail L (.param i)
  | .list t, _ => Avail L (.list t)
  | .bag t, _ => Avail L (.bag t)
  | .tuple ts, _ => Avail L (.tuple ts)
  | .adt i a vs, _ => Avail L (.adt i a vs)
  | .table k v, _ => Avail L (.table k v)
def CodesOk : (ts : List Ty) → Codes L ts → Prop
  | [], () => True
  | t :: ts, (c, cs) => CodeOk t c ∧ CodesOk ts cs
end

end

section
variable {L : Layout} {P : List AnySite} {ds : List (String × ExternalDeclaredV)} {H : List HandleSite}

theorem codeOk_ofTerm : {t : Ty} → {x : Term} → {c : Code L t} → Code.ofTerm? t x = some c → Avail L t →
    CodeOk L P ds H t c
  | .fn .., _, _, h, _ => by simp [Code.ofTerm?] at h
  | .dsl k a, _, _, h, ha => by cases k <;> simp_all [Code.ofTerm?, Dsl.coding, DslCoding.ofTerm?, CodeOk, DslOk]
  | .int, _, _, _, ha | .str, _, _, _, ha | .point _, _, _, _, ha | .id, _, _, _, ha | .param _, _, _, _, ha
  | .list _, _, _, _, ha | .bag _, _, _, _, ha | .tuple _, _, _, _, ha | .adt .., _, _, _, ha | .table .., _, _, _, ha | .span, _, _, _, ha | .bool, _, _, _, ha => ha

theorem avail_of_term : {t : Ty} → {c : Code L t} → {x : Term} → Code.term? t c = some x → CodeOk L P ds H t c →
    Avail L t
  | .fn .., _, _, h, _ => by simp [Code.term?] at h
  | .dsl k a, _, _, h, ha => by cases k <;> simp_all [Code.term?, Dsl.coding, DslCoding.term?, CodeOk, DslOk]
  | .int, _, _, _, ha | .str, _, _, _, ha | .point _, _, _, _, ha | .id, _, _, _, ha | .param _, _, _, _, ha
  | .list _, _, _, _, ha | .bag _, _, _, _, ha | .tuple _, _, _, _, ha | .adt .., _, _, _, ha | .table .., _, _, _, ha | .span, _, _, _, ha | .bool, _, _, _, ha => ha

theorem codesOk_ofTerms : {ts : List Ty} → {xs : List Term} → {cs : Codes L ts} → Codes.ofTerms? ts xs = some cs →
    (∀ t ∈ ts, Avail L t) → CodesOk L P ds H ts cs
  | [], [], (), _, _ => trivial
  | t :: ts, x :: xs, (c, cs), h, ha => by
    simp only [Codes.ofTerms?, Option.bind_eq_bind, Option.pure_def] at h
    cases hc : Code.ofTerm? (L := L) t x with
    | none => simp [hc] at h
    | some c' =>
      cases hcs : Codes.ofTerms? (L := L) ts xs with
      | none => simp [hc, hcs] at h
      | some cs' =>
        simp only [hc, hcs, Option.bind_some] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨codeOk_ofTerm hc (ha t (by simp)), codesOk_ofTerms hcs fun u hu => ha u (by simp [hu])⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [Codes.ofTerms?] at h

theorem codeOk_share : (t : Ty) → (c : Code L t) → CodeOk L P ds H t c → CodeOk L P ds H t (Code.share t c)
  | .fn .., _, h => h
  | .dsl k a, _, h => by cases k <;> exact h
  | .int, _, h | .str, _, h | .point _, _, h | .id, _, h | .param _, _, h
  | .list _, _, h | .bag _, _, h | .tuple _, _, h | .adt .., _, h | .table .., _, h | .span, _, h | .bool, _, h => h

theorem codesOk_share : (ts : List Ty) → (cs : Codes L ts) → CodesOk L P ds H ts cs →
    CodesOk L P ds H ts (Codes.share ts cs)
  | [], (), _ => trivial
  | t :: ts, (c, cs), ⟨h, hs⟩ => ⟨codeOk_share t c h, codesOk_share ts cs hs⟩

theorem codesOk_append : {a b : List Ty} → (xs : Codes L a) → (ys : Codes L b) → CodesOk L P ds H a xs →
    CodesOk L P ds H b ys → CodesOk L P ds H (a ++ b) (Codes.append xs ys)
  | [], _, (), _, _, h => h
  | _ :: _, _, (_, xs), ys, ⟨h, hs⟩, h' => ⟨h, codesOk_append xs ys hs h'⟩

theorem codeOk_var : {Γ : List Ty} → {t : Ty} → (v : Var Γ t) → (σ : Codes L Γ) → CodesOk L P ds H Γ σ →
    CodeOk L P ds H t (v.code σ)
  | _ :: _, _, .here, (_, _), ⟨h, _⟩ => h
  | _ :: _, _, .there v, (_, ss), ⟨_, h⟩ => codeOk_var v ss h

theorem avail_int : Avail L .int := fun _ => trivial
theorem avail_str : Avail L .str := fun _ => trivial

end

/-- `dsl` gives a default term for each structure type with a sort that `D` holds (only data when `fx` is false). -/
def DslDefaults (D : Dsl → List Ty → Prop) (dsl : Dsl → List Ty → Option Term) (fx : Bool) : Prop :=
  ∀ k a, (Ty.dsl k a).sorted = true → (fx = false → (Ty.dsl k a).isData = true) → D k a → (dsl k a).isSome = true

section
variable {L : Layout} {D : Dsl → List Ty → Prop} {dsl : Dsl → List Ty → Option Term} {fx : Bool}

mutual
/-- A type with a sort whose datatypes are in the layout has a default term, given one for each structure type it
holds (`fx` false: only data, so no effect). -/
theorem defaultWith_isSome (hd : DslDefaults D dsl fx) : (t : Ty) → Layout.HasWith L D t → t.sorted = true → (fx = false → t.isData = true) →
    (defaultWith L dsl t).isSome = true
  | .int, _, _, _ | .point _, _, _, _ | .str, _, _, _ | .span, _, _, _ | .bool, _, _, _ => rfl
  | .adt i a vs, ⟨hv, hf⟩, hs, hx => by
    obtain ⟨⟨d, n⟩, hd'⟩ := Option.isSome_iff_exists.1 hf
    have h := firstWith_isSome hd vs hv hs (by simpa [Ty.isData] using hx)
    obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.1 h
    simp [defaultWith, hd', hxs]
  | .tuple ts, ⟨hv, hf⟩, hs, hx => by
    obtain ⟨⟨d, n⟩, hd'⟩ := Option.isSome_iff_exists.1 hf
    obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.1 (defaultsWith_isSome hd ts hv hs (by simpa [Ty.isData] using hx))
    simp [defaultWith, hd', hxs]
  | .id, hf, _, _ => by
    obtain ⟨⟨d, n⟩, hd'⟩ := Option.isSome_iff_exists.1 hf
    simp [defaultWith, hd']
  | .bag t, ⟨hv, ht, hf⟩, hs, hx => by
    obtain ⟨⟨d, n⟩, hd'⟩ := Option.isSome_iff_exists.1 hf
    obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 ht
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.1 (defaultWith_isSome hd t hv hs (by simpa [Ty.isData] using hx))
    simp [defaultWith, Layout.coll?_of hd' hdt, hx']
  | .list t, ⟨hv, ht, hf⟩, hs, hx => by
    obtain ⟨⟨d, n⟩, hd'⟩ := Option.isSome_iff_exists.1 hf
    obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 ht
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.1 (defaultWith_isSome hd t hv hs (by simpa [Ty.isData] using hx))
    simp [defaultWith, Layout.coll?_of hd' hdt, hx']
  | .table k w, ⟨hk, hw, ht, hf⟩, hs, hx => by
    simp only [Ty.sorted, Bool.and_eq_true] at hs
    have hx2 : fx = false → k.isData = true ∧ w.isData = true := fun h => by simpa [Ty.isData] using hx h
    obtain ⟨⟨d, n⟩, hd'⟩ := Option.isSome_iff_exists.1 hf
    obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 ht
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.1 (defaultWith_isSome hd k hk hs.1 fun h => (hx2 h).1)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (defaultWith_isSome hd w hw hs.2 fun h => (hx2 h).2)
    simp [defaultWith, Layout.coll?_of hd' hdt, hx', hy]
  | .dsl k a, hD, hs, hx => hd k a hs hx hD
  | .fn .., _, hs, _ | .param _, _, hs, _ => by simp [Ty.sorted] at hs
theorem defaultsWith_isSome (hd : DslDefaults D dsl fx) : (ts : List Ty) → Layout.HasWiths L D ts → Ty.sorteds ts = true →
    (fx = false → Ty.isDatas ts = true) → (defaultsWith L dsl ts).isSome = true
  | [], _, _, _ => rfl
  | t :: ts, ⟨ht, hts⟩, hs, hx => by
    simp only [Ty.sorteds, Bool.and_eq_true] at hs
    have hx2 : fx = false → t.isData = true ∧ Ty.isDatas ts = true := fun h => by simpa [Ty.isDatas] using hx h
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.1 (defaultWith_isSome hd t ht hs.1 fun h => (hx2 h).1)
    obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.1 (defaultsWith_isSome hd ts hts hs.2 fun h => (hx2 h).2)
    simp [defaultsWith, hx', hxs]
theorem firstWith_isSome (hd : DslDefaults D dsl fx) : (vs : List (List Ty)) → Layout.HasWithss L D vs → Ty.sortedss vs = true →
    (fx = false → Ty.isDatass vs = true) → (firstWith L dsl vs).isSome = true
  | [], _, _, _ => rfl
  | fs :: _, ⟨hfs, _⟩, hs, hx => by
    simp only [Ty.sortedss, Bool.and_eq_true] at hs
    exact defaultsWith_isSome hd fs hfs hs.1 fun h => by simp only [Ty.isDatass, Bool.and_eq_true] at hx; exact (hx h).1
end

end

section
variable {L : Layout}

theorem effectFields_sorted (hL : SortedLayout L) {e : Ty} {fs : List Ty} (h : fs ∈ L.effectFields e) :
    Ty.sorteds fs = true ∧ (Ty.tuple fs).isData = true := by
  simp only [Layout.effectFields, Layout.effectsOf, Layout.ownsOf, List.mem_append, List.mem_map, List.mem_filter] at h
  rcases h with ⟨k, ⟨hk, -⟩, rfl⟩ | ⟨k, ⟨hk, -⟩, rfl⟩
  · exact hL.effects k hk
  · exact hL.owns k hk

theorem sorted_dsl_data {k : Dsl} {a : List Ty} (h : (Ty.dsl k a).isData = true) : k = .fresh := by
  simpa [Ty.isData] using h

theorem hasWiths_of_head? {D : Dsl → List Ty → Prop} : {vs : List (List Ty)} → {fs : List Ty} →
    Layout.HasWithss L D vs → vs.head? = some fs → Layout.HasWiths L D fs
  | _ :: _, _, ⟨h, _⟩, rfl => h

theorem mapM_defaultWith (dsl : Dsl → List Ty → Option Term) : (fs : List Ty) →
    fs.mapM (defaultWith L dsl) = defaultsWith L dsl fs
  | [] => rfl
  | f :: fs => by
    simp only [List.mapM_cons, defaultsWith, mapM_defaultWith dsl fs]

/-- A type with a sort whose datatypes are in the layout has the default term free slots hold. -/
theorem defaultT_isSome (hL : SortedLayout L) {t : Ty} (h : L.Has t) (hs : t.sorted = true) : (defaultT L t).isSome = true := by
  refine defaultWith_isSome (fx := true) ?_ t h hs (by simp)
  intro k a hks _ hD
  cases k <;> try (simp [Ty.sorted] at hks; done)
  case fresh => rfl
  case effect =>
    match a, hks, hD with
    | [e], _, ⟨hfs, hf⟩ =>
      obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hf
      simp only [effectDefault, hd]
      cases hh : (L.effectFields e).head? with
      | none => rfl
      | some fs =>
        obtain ⟨hso, hda⟩ := effectFields_sorted hL (List.mem_of_mem_head? hh)
        have hd' := defaultsWith_isSome (D := fun _ _ => True) (fx := false)
          (dsl := freshDefault) (fun k a _ hx _ => by
            obtain rfl := sorted_dsl_data (hx rfl); rfl) fs (hasWiths_of_head? hfs hh) hso
            (fun _ => by simpa [Ty.isData] using hda)
        rw [← mapM_defaultWith] at hd'
        obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.1 hd'
        simp [hys]
    | [], hks, _ | _ :: _ :: _, hks, _ => simp [Ty.sorted] at hks

end

section
variable {L : Layout}

/-- The layout found the type: its datatypes are in it, and it has a sort. -/
def Got (L : Layout) (t : Ty) : Prop := L.Has t ∧ t.sorted = true

theorem got_of_find (hL : SortedLayout L) {t : Ty} (ha : Avail L t) {x : Nat × Nat} (h : L.find? t = some x) : Got L t :=
  ⟨has_of_find hL ha h, sorted_of_find hL h⟩

theorem avail_of_got {t : Ty} (h : Got L t) : Avail L t := fun _ => h.1

theorem findE_sound (hL : SortedLayout L) {t : Ty} (ha : Avail L t) (hf : L.Has t → (L.find? t).isSome = true) :
    Sound (fun x => L.find? t = some x ∧ Got L t) (L.findE t) :=
  sound_mono (sound_lacks ha hf) fun _ hx => ⟨hx, got_of_find hL ha hx⟩

theorem foundOf_sound (hL : SortedLayout L) {t : Ty} (ha : Avail L t) (hf : L.Has t → (L.find? t).isSome = true) :
    Sound (fun _ => Got L t) (Found.of L t) := by
  unfold Found.of; split
  · rename_i d n h; exact got_of_find hL ha h
  · rename_i h
    have := sound_lacks (o := L.find? t) ha hf
    rw [h] at this; exact this

theorem tupleD_sound (hL : SortedLayout L) {ts : List Ty} (ha : Avail L (.tuple ts)) :
    Sound (fun d => (∃ n, L.find? (.tuple ts) = some (d, n)) ∧ Got L (.tuple ts)) (tupleD L ts) := by
  unfold tupleD; split
  · rename_i d n h; exact ⟨⟨n, h⟩, got_of_find hL ha h⟩
  · rename_i h
    cases hg : (lacks (.tuple ts)).isLayout with
    | false => exact hg
    | true => have := (ha (lacks_gap hg)).2; simp [h] at this

theorem sound_of_some {α : Type} {x : Except EncodeGap α} {q : α → Prop}
    (h : Sound (fun o => ∀ p, o = some p → q p) (some <$> x)) : Sound q x := by
  cases x with
  | error => exact h
  | ok a => exact h a rfl

theorem adtCtor_sound {i : Nat} {a : List Ty} {vs : List (List Ty)} (ha : Avail L (.adt i a vs)) (k : Nat)
    (fs : List Term) : Sound (fun _ => True) (adtCtor L i a vs k fs) := by
  unfold adtCtor; split
  · trivial
  · rename_i h
    cases hg : (lacks (.adt i a vs)).isLayout with
    | false => exact hg
    | true => have := (ha (lacks_gap hg)).2; simp [h] at this

theorem ctorOf_sound {i : Nat} {a : List Ty} {vs : List (List Ty)} (ha : Avail L (.adt i a vs)) (k : Nat)
    (fs : List Term) : Sound (fun _ => True) (ctorOf L (.adt i a vs) k fs) :=
  adtCtor_sound ha k fs

theorem collD_sound (hL : SortedLayout L) {c : Ty} {item : List Ty} (ha : Avail L c)
    (hf : L.Has c → (L.find? c).isSome = true ∧ (L.find? (.tuple (Ty.bool :: item))).isSome = true) :
    Sound (fun r => L.find? c = some (r.1, r.2.1) ∧ Got L c) (collD L c item) := by
  unfold collD
  cases hc : L.coll? c item with
  | some r =>
    obtain ⟨d, n, dt⟩ := r
    have h := (Layout.coll?_eq.1 hc).1
    exact ⟨h, got_of_find hL ha h⟩
  | none =>
    cases hg : (lacks c).isLayout with
    | false => exact hg
    | true =>
      have := Layout.coll?_isSome.2 (hf (ha (lacks_gap hg)))
      rw [hc] at this; cases this

theorem defaultSE_ok (hL : SortedLayout L) {t : Ty} (h : Got L t) : ∃ x, defaultSE L t = .ok x := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (defaultT_isSome hL h.1 h.2)
  exact ⟨⟨x⟩, need_ok.2 (by simp [defaultS, hx])⟩

theorem defaultsS_isSome (hL : SortedLayout L) : {item : List Ty} → (∀ t ∈ item, Got L t) →
    (defaultsS L item).isSome = true
  | [], _ => rfl
  | t :: ts, h => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (defaultT_isSome hL (h t (by simp)).1 (h t (by simp)).2)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (defaultsS_isSome hL (item := ts) fun u hu => h u (by simp [hu]))
    simp [defaultsS, defaultS, hx, hy]

theorem defaultItems_ok (hL : SortedLayout L) {item : List Ty} (h : ∀ t ∈ item, Got L t) :
    ∃ x, defaultItems L item = .ok x := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (defaultsS_isSome hL h)
  exact ⟨x, need_ok.2 hx⟩

theorem emptySlots_ok (hL : SortedLayout L) {item : List Ty} (h : ∀ t ∈ item, Got L t) (n : Nat) :
    ∃ x, emptySlots L item n = .ok x := by
  obtain ⟨x, hx⟩ := defaultItems_ok hL h
  exact ⟨_, by simp [emptySlots, hx]; rfl⟩

theorem got_bag {a : Ty} (h : Got L (.bag a)) : Got L a ∧ (L.find? (.bag a)).isSome = true ∧
    (L.find? (.tuple [Ty.bool, a])).isSome = true :=
  ⟨⟨h.1.1, by simpa [Ty.sorted] using h.2⟩, h.1.2.2, h.1.2.1⟩

theorem got_list {a : Ty} (h : Got L (.list a)) : Got L a ∧ (L.find? (.list a)).isSome = true ∧
    (L.find? (.tuple [Ty.bool, a])).isSome = true :=
  ⟨⟨h.1.1, by simpa [Ty.sorted] using h.2⟩, h.1.2.2, h.1.2.1⟩

theorem got_table {k w : Ty} (h : Got L (.table k w)) : Got L k ∧ Got L w ∧ (L.find? (.table k w)).isSome = true ∧
    (L.find? (.tuple [Ty.bool, k, w])).isSome = true := by
  have hs := h.2
  simp only [Ty.sorted, Bool.and_eq_true] at hs
  exact ⟨⟨h.1.1, hs.1⟩, ⟨h.1.2.1, hs.2⟩, h.1.2.2.2, h.1.2.2.1⟩

theorem got_mems {D : Dsl → List Ty → Prop} (hD : D = Layout.HasDsl L) : {ts : List Ty} → Layout.HasWiths L D ts →
    Ty.sorteds ts = true → ∀ t ∈ ts, Got L t
  | _ :: _, ⟨h, _⟩, hs, _, .head _ => by
    subst hD; simp only [Ty.sorteds, Bool.and_eq_true] at hs; exact ⟨h, hs.1⟩
  | _ :: _, ⟨_, h⟩, hs, t, .tail _ ht => by
    simp only [Ty.sorteds, Bool.and_eq_true] at hs; exact got_mems hD h hs.2 t ht

theorem got_tuple {ts : List Ty} (h : Got L (.tuple ts)) : ∀ t ∈ ts, Got L t :=
  got_mems rfl h.1.1 (by simpa [Ty.sorted] using h.2)

theorem hasWithss_get {D : Dsl → List Ty → Prop} : {vs : List (List Ty)} → Layout.HasWithss L D vs →
    Ty.sortedss vs = true → (k : Fin vs.length) → Layout.HasWiths L D (vs.get k) ∧ Ty.sorteds (vs.get k) = true
  | _ :: _, ⟨h, _⟩, hs, ⟨0, _⟩ => by simp only [Ty.sortedss, Bool.and_eq_true] at hs; exact ⟨h, hs.1⟩
  | _ :: vs, ⟨_, h⟩, hs, ⟨k + 1, hk⟩ => by
    simp only [Ty.sortedss, Bool.and_eq_true] at hs
    exact hasWithss_get (vs := vs) h hs.2 ⟨k, by simpa using hk⟩

theorem got_adt {i : Nat} {a : List Ty} {vs : List (List Ty)} (h : Got L (.adt i a vs)) (k : Fin vs.length) :
    ∀ t ∈ vs.get k, Got L t := by
  obtain ⟨⟨hv, _⟩, hs⟩ := h
  have := hasWithss_get hv hs k
  exact got_mems rfl this.1 this.2

theorem collOf_sound (hL : SortedLayout L) {c : Ty} {item : List Ty} (S : List (Slot (item.map L.sort))) (ha : Avail L c)
    (hf : L.Has c → (L.find? c).isSome = true ∧ (L.find? (.tuple (Ty.bool :: item))).isSome = true)
    {hs : L.sort c = .dt (L.dtOf c)} (hi : Got L c → ∀ t ∈ item, Got L t) : Sound (fun _ => True) (collOf L c item S hs) := by
  unfold collOf
  refine sound_bind (collD_sound hL ha hf) fun r hr => ?_
  obtain ⟨x, hx⟩ := defaultItems_ok hL (hi hr.2)
  simp only [hx]; trivial

theorem listOf_sound (hL : SortedLayout L) {t : Ty} (items : List (TTerm (L.sort t))) (ha : Avail L (.list t)) :
    Sound (fun _ => True) (listOf L t items) := by
  unfold listOf
  refine sound_bind (collD_sound hL ha fun h => ⟨h.2.2, h.2.1⟩) fun r hr => ?_
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (defaultT_isSome hL (got_list hr.2).1.1 (got_list hr.2).1.2)
  have hx' : need (lacks t) (defaultS L t) = .ok ⟨x⟩ := need_ok.2 (by simp [defaultS, hx])
  simp only [hx']
  split <;> trivial

end

section
variable {L : Layout} {P : List AnySite} {ds : List (String × ExternalDeclaredV)} {H : List HandleSite}

theorem sound_need_unencodable {α : Type} {l : Unencodable} {o : Option α} : Sound (fun a => o = some a) (need (.unencodable l) o) :=
  sound_need fun _ => rfl

mutual
theorem encodePat_sound (hL : SortedLayout L) : {t : Ty} → {Δ : List Ty} → (p : Pat t Δ) → (s : Code L t) →
    CodeOk L P ds H t s → Sound (fun r => CodesOk L P ds H Δ r.2) (encodePat L p s)
  | _, _, .wild, _, _ => trivial
  | _, _, .bind, _, h => ⟨h, trivial⟩
  | _, _, .int _, _, _ => trivial
  | _, _, .str lit, _, _ => trivial
  | _, _, .bool _, _, _ => trivial
  | _, _, @Pat.tuple ts _ ps, s, h => by
    simp only [encodePat]
    refine sound_bind (foundOf_sound hL h fun g => g.2) fun _ hd => sound_bind sound_need_unencodable fun fs hfs => ?_
    exact encodePats_sound hL ps fs (codesOk_ofTerms ((Codes.sels?_eq _ _ _ _ _).symm.trans hfs)
      fun t ht => avail_of_got (got_tuple hd t ht))
  | _, _, @Pat.ctor i args vs _ v ps, s, h => by
    simp only [encodePat]
    refine sound_bind (foundOf_sound hL h fun g => g.2) fun _ hd => sound_bind sound_need_unencodable fun fs hfs => ?_
    refine sound_bind (encodePats_sound hL ps fs (codesOk_ofTerms ((Codes.sels?_eq _ _ _ _ _).symm.trans hfs)
      fun t ht => avail_of_got (got_adt hd v t ht)))
      fun ⟨m', δ⟩ hδ => ?_
    exact hδ
  | _, _, .as p, s, h => by
    simp only [encodePat]
    exact sound_bind (encodePat_sound hL p s h) fun ⟨m, δ⟩ hδ => codesOk_append _ _ hδ ⟨h, trivial⟩
theorem encodePats_sound (hL : SortedLayout L) : {ts : List Ty} → {Δ : List Ty} → (ps : Pats ts Δ) → (ss : Codes L ts) →
    CodesOk L P ds H ts ss → Sound (fun r => CodesOk L P ds H Δ r.2) (encodePats L ps ss)
  | _, _, .nil, (), _ => trivial
  | _, _, .cons p ps, (s, ss), ⟨h, hs⟩ => by
    simp only [encodePats]
    exact sound_bind (encodePat_sound hL p s h) fun ⟨m1, δ1⟩ h1 =>
      sound_bind (encodePats_sound hL ps ss hs) fun ⟨m2, δ2⟩ h2 => codesOk_append _ _ h1 h2
end

end

section
variable {L : Layout} {P : List AnySite} {ds : List (String × ExternalDeclaredV)} {H : List HandleSite}

theorem sound_termE {t : Ty} {c : Code L t} : Sound (fun x => Code.term? t c = some x) (Code.termE t c) :=
  sound_need fun _ => rfl

theorem sound_sortedE {t : Ty} {c : Code L t} : Sound (fun x => Code.sorted? t c = some x) (Code.sortedE t c) :=
  sound_need fun _ => rfl

theorem sound_mapM {α β : Type} {g : α → Except EncodeGap β} : (xs : List α) → (∀ x ∈ xs, Sound (fun _ => True) (g x)) →
    Sound (fun _ => True) (xs.mapM g)
  | [], _ => trivial
  | x :: xs, h => by
    rw [List.mapM_cons]
    exact sound_bind (h x (by simp)) fun _ _ =>
      sound_bind (sound_mapM xs fun y hy => h y (by simp [hy])) fun _ _ => trivial

theorem slotTerms_sound {ps : List Ty} {r : Ty} {ss : List SmtSort} {f : Code L (.fn ps r)}
    (hf : CodeOk L P ds H (.fn ps r) f) (hps : ∀ t ∈ ps, Avail L t) (hr : Avail L r) (S : List (Slot ss))
    (hss : ps.map L.sort = ss) : Sound (fun _ => True) (slotTerms f S hss) := by
  unfold slotTerms
  refine sound_mapM S fun sl _ => ?_
  unfold slotApply
  refine sound_bind (sound_bind sound_need_unencodable fun xs hxs =>
    hf xs (codesOk_ofTerms ((Codes.ofItems?_eq L ps _).symm.trans hxs) hps) hr) fun _ _ => ?_
  exact sound_bind (sound_need fun _ => rfl) fun _ _ => trivial

theorem slotTerms_sound1 {a r : Ty} {f : Code L (.fn [a] r)} (hf : CodeOk L P ds H (.fn [a] r) f)
    (ha : Got L a) (hr : Avail L r) (S : List (Slot [L.sort a])) : Sound (fun _ => True) (slotTerms f S) :=
  slotTerms_sound hf (by simpa using avail_of_got ha) hr S rfl

theorem slotTerms_sound2 {k v r : Ty} {f : Code L (.fn [k, v] r)} (hf : CodeOk L P ds H (.fn [k, v] r) f)
    (hk : Got L k) (hv : Got L v) (hr : Avail L r) (S : List (Slot [L.sort k, L.sort v])) :
    Sound (fun _ => True) (slotTerms f S) :=
  slotTerms_sound hf (by simp [avail_of_got hk, avail_of_got hv]) hr S rfl

mutual
theorem eqFn_sound (hL : SortedLayout L) : (t : Ty) → Avail L t → Sound (fun _ => True) (eqFn L t)
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => trivial
  | .dsl _ _, _ => by unfold eqFn; split <;> trivial
  | .tuple ts, ha => by
    unfold eqFn; split
    · trivial
    · exact sound_bind (foundOf_sound hL ha fun h => h.2) fun _ hd =>
        sound_bind (eqFns_sound hL ts fun t ht => avail_of_got (got_tuple hd t ht)) fun _ _ => trivial
  | .adt i a vs, ha => by
    unfold eqFn; split
    · trivial
    · refine sound_bind (foundOf_sound hL ha fun h => h.2) fun _ hd => ?_
      refine sound_bind (eqFnss_sound hL vs fun fs hfs t ht => ?_) fun _ _ => trivial
      obtain ⟨k, rfl⟩ := List.get_of_mem hfs
      exact avail_of_got (got_adt hd k t ht)
  | .bag a, ha => by
    unfold eqFn
    refine sound_bind (collD_sound hL ha fun h => ⟨h.2.2, h.2.1⟩) fun _ hr => ?_
    exact sound_bind (eqFn_sound hL a (avail_of_got (got_bag hr.2).1)) fun _ _ => trivial
  | .table k v, ha => by
    unfold eqFn
    refine sound_bind (collD_sound hL ha fun h => ⟨h.2.2.2, h.2.2.1⟩) fun _ hr => ?_
    obtain ⟨dv, hdv⟩ := defaultSE_ok hL (got_table hr.2).2.1
    refine sound_bind_ok hdv ?_
    exact sound_bind (eqFn_sound hL k (avail_of_got (got_table hr.2).1)) fun _ _ =>
      sound_bind (eqFn_sound hL v (avail_of_got (got_table hr.2).2.1)) fun _ _ => trivial
  | .list a, ha => by
    unfold eqFn
    refine sound_bind (collD_sound hL ha fun h => ⟨h.2.2, h.2.1⟩) fun _ hr => ?_
    obtain ⟨dv, hdv⟩ := defaultSE_ok hL (got_list hr.2).1
    refine sound_bind_ok hdv ?_
    exact sound_bind (eqFn_sound hL a (avail_of_got (got_list hr.2).1)) fun _ _ => trivial
  | .fn .., _ | .param _, _ => rfl
theorem eqFns_sound (hL : SortedLayout L) : (ts : List Ty) → (∀ t ∈ ts, Avail L t) →
    Sound (fun _ => True) (eqFns L ts)
  | [], _ => trivial
  | t :: ts, h => by
    unfold eqFns
    exact sound_bind (eqFn_sound hL t (h t (.head _))) fun _ _ =>
      sound_bind (eqFns_sound hL ts fun t' ht => h t' (.tail _ ht)) fun _ _ => trivial
theorem eqFnss_sound (hL : SortedLayout L) : (vs : List (List Ty)) → (∀ fs ∈ vs, ∀ t ∈ fs, Avail L t) →
    Sound (fun _ => True) (eqFnss L vs)
  | [], _ => trivial
  | ts :: vs, h => by
    unfold eqFnss
    exact sound_bind (eqFns_sound hL ts (h ts (.head _))) fun _ _ =>
      sound_bind (eqFnss_sound hL vs fun fs hfs => h fs (.tail _ hfs)) fun _ _ => trivial
end

theorem eqCode_sound (hL : SortedLayout L) {t : Ty} (x y : Code L t) (hx : CodeOk L P ds H t x) :
    Sound (fun _ => True) (eqCode L t x y) := by
  unfold eqCode
  have hf : Sound (fun _ => True) (eqFn L t) := by
    cases t with
    | dsl k a => unfold eqFn; split <;> trivial
    | fn => exact rfl
    | _ => exact eqFn_sound hL _ hx
  exact sound_bind hf fun _ _ => sound_bind sound_sortedE fun _ _ => sound_bind sound_sortedE fun _ _ => trivial

theorem encodeBin_sound (hL : SortedLayout L) {a b c : Ty} (op : BinOp a b c) (x : Code L a) (y : Code L b)
    (hx : CodeOk L P ds H a x) (hc : Avail L c) : Sound (fun r => CodeOk L P ds H c r) (encodeBin L op x y) := by
  cases op with
  | eq => exact sound_bind (eqCode_sound hL x y hx) fun _ _ => hc
  | ne => exact sound_bind (eqCode_sound hL x y hx) fun _ _ => hc
  | add | sub | mul | div | mod | lt | le | gt | ge | and | or | concat => exact hc

end

theorem optSame_self {α : Type} {f : α → α → Bool} (hf : ∀ a, f a a = true) : (a : Option α) → optSame f a a = true
  | none => rfl
  | some a => hf a

theorem EffectKey.same_self (a : EffectKey) : a.same a = true := by
  have h1 := optSame_self (f := fun x y => (Ty.same x y).isSome) (fun t => Ty_same_self t) a.rejection
  have h2 := optSame_self SiteKey.same_self a.ensures.get?
  simp [EffectKey.same, Ty_same_self, SiteKey.same_self, h1, h2]

theorem sitesOf_mono {S S' : List AnySite} (h : ∀ s ∈ S, s ∈ S') {t : Ty} {x : (Γ : List Ty) × DataSite Γ t}
    (hx : x ∈ sitesOf S t) : x ∈ sitesOf S' t :=
  mem_sitesOf.2 (h _ (mem_sitesOf.1 hx))

/-- What a layout covers of a program with sites `P` and declarations `ds`: its datatypes and kinds have sorts, and it
has every request kind the program can make whose fields are data with sorts. -/
structure Covers (L : Layout) (P : List AnySite) (ds : List (String × ExternalDeclaredV)) : Prop where
  sorted : SortedLayout L
  requests : ∀ e, ∀ sh ∈ requestShapesAt ds e P, Ty.sorteds sh.key.fields = true →
    (Ty.tuple sh.key.fields).isData = true → sh.key ∈ L.effects

/-- The layout has every own kind a send can make in a function with sites `P` and handles `H`, whose fields are data
with sorts: each handle it can name with each site its `on_answer` can be at. -/
def _root_.Tazuna.Ir.SendSite.Covered (L : Layout) (P : List AnySite) (H : List HandleSite) (w : SendSite) : Prop :=
  (∀ n r e c i j, HandleSite.command (some n) r e c i j ∈ w.handlesIn H →
    ∀ s ∈ sitesOf (w.sitesIn P) (Ty.fn [Ty.result Ty.nil j] (.list e)), Ty.sorteds [i, .tuple s.1] = true →
      (Ty.tuple [i, .tuple s.1]).isData = true → OwnKey.command e n c i j ⟨s.2.site, s.1⟩ ∈ L.owns) ∧
  (∀ n r e c i o, HandleSite.query (some n) r c i o ∈ w.handlesIn H →
    ∀ s ∈ sitesOf (w.sitesIn P) (Ty.fn [o] (.list e)), Ty.sorteds [i, .tuple s.1] = true →
      (Ty.tuple [i, .tuple s.1]).isData = true → OwnKey.query e n c i o ⟨s.2.site, s.1⟩ ∈ L.owns)

theorem sitesIn_mono {w : SendSite} {P P' : List AnySite} (h : ∀ s ∈ P', s ∈ P) : ∀ s ∈ w.sitesIn P', s ∈ w.sitesIn P := by
  intro s hs
  unfold SendSite.sitesIn at hs ⊢
  split at hs <;> simp_all [List.mem_filter]

theorem handlesIn_mono {w : SendSite} {H H' : List HandleSite} (h : ∀ x ∈ H', x ∈ H) :
    ∀ x ∈ w.handlesIn H', x ∈ w.handlesIn H := by
  intro x hx
  unfold SendSite.handlesIn at hx ⊢
  split at hx <;> simp_all

theorem sitesIn_sub {w : SendSite} {P : List AnySite} {s : AnySite} (h : s ∈ w.sitesIn P) : s ∈ P := by
  unfold SendSite.sitesIn at h
  split at h
  · exact (List.mem_filter.1 h).1
  · exact h

/-- A send covered for a function covers it for one with fewer sites and handles. -/
theorem SendSite.Covered.mono {L : Layout} {P P' : List AnySite} {H H' : List HandleSite} {w : SendSite}
    (hw : w.Covered L P H) (hP : ∀ s ∈ P', s ∈ P) (hH : ∀ x ∈ H', x ∈ H) : w.Covered L P' H' :=
  ⟨fun n r e c i j hh s hs => hw.1 n r e c i j (handlesIn_mono hH _ hh) s (sitesOf_mono (sitesIn_mono hP) hs),
    fun n r e c i o hh s hs => hw.2 n r e c i o (handlesIn_mono hH _ hh) s (sitesOf_mono (sitesIn_mono hP) hs)⟩

section
variable {L : Layout}

theorem hasWithss_mem {D : Dsl → List Ty → Prop} : {vs : List (List Ty)} → Layout.HasWithss L D vs → ∀ fs ∈ vs,
    Layout.HasWiths L D fs
  | _ :: _, ⟨h, _⟩, _, .head _ => h
  | _ :: _, ⟨_, h⟩, fs, .tail _ hm => hasWithss_mem h fs hm

theorem tupleD_of_find {ts : List Ty} (h : (L.find? (.tuple ts)).isSome = true) : ∃ d, tupleD L ts = .ok d := by
  obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 h
  exact ⟨d, by simp [tupleD, hd]⟩

theorem lacksKind_gap {name : String} {fields : List Ty} (h : (lacksKind name fields).isLayout = true) :
    Ty.sorteds fields = true ∧ (Ty.tuple fields).isData = true := by
  unfold lacksKind at h
  split at h
  · cases h
  · split at h
    · rename_i h1 h2; simp at h1; exact ⟨h2, h1⟩
    · cases h

theorem mem_of_findIdx {α : Type} {p : α → Bool} {xs : List α} {k : Nat} (h : xs.findIdx? p = some k) :
    ∃ x ∈ xs, p x = true := by
  have : (xs.findIdx? p).isSome = true := by simp [h]
  simpa [List.findIdx?_isSome, List.any_eq_true] using this

/-- An effect of a kind the layout must have: its variant is found, else its fields are no data with sorts. -/
theorem effectT_sound (hL : SortedLayout L) (key : EffectKey) (input : Term) (ens answer : List Term)
    (he : Avail L (.dsl .effect [key.event]))
    (hk : Ty.sorteds key.fields = true → (Ty.tuple key.fields).isData = true → key ∈ L.effects) :
    Sound (fun _ => True) (effectT L key input ens answer) := by
  unfold effectT
  refine sound_bind (foundOf_sound hL he fun h => h.2) fun _ hd => ?_
  refine sound_bind (sound_need fun hn => ?_) fun k hk' => ?_
  · cases hg : (lacksKind key.name key.fields).isLayout with
    | false => rfl
    | true =>
      obtain ⟨h1, h2⟩ := lacksKind_gap hg
      have hm : key ∈ L.effectsOf key.event := List.mem_filter.2 ⟨hk h1 h2, by simp [Ty_same_self]⟩
      have : ((L.effectsOf key.event).findIdx? (·.same key)).isSome = true := by
        simpa [List.findIdx?_isSome, List.any_eq_true] using ⟨key, hm, EffectKey.same_self key⟩
      simp [hn] at this
  · obtain ⟨x, hx, hxs⟩ := mem_of_findIdx hk'
    obtain rfl := EffectKey.eq_of_same hxs
    have hf : Layout.HasWiths L (fun _ _ => True) x.fields :=
      hasWithss_mem hd.1.1 _ (List.mem_append_left _ (List.mem_map_of_mem hx))
    obtain ⟨de, hde⟩ := tupleD_of_find hf.2.1.2
    obtain ⟨da, hda⟩ := tupleD_of_find hf.2.2.1.2
    simp only [hde, hda]; trivial

/-- An effect of an own kind the layout must have: its variant is found, else its fields are no data with sorts. -/
theorem ownT_sound (hL : SortedLayout L) (key : OwnKey) (input : Term) (answer : List Term)
    (he : Avail L (.dsl .effect [key.event]))
    (hk : Ty.sorteds key.fields = true → (Ty.tuple key.fields).isData = true → key ∈ L.owns) :
    Sound (fun _ => True) (ownT L key input answer) := by
  unfold ownT
  refine sound_bind (foundOf_sound hL he fun h => h.2) fun _ hd => ?_
  refine sound_bind (sound_need fun hn => ?_) fun k hk' => ?_
  · cases hg : (lacksKind key.name key.fields).isLayout with
    | false => rfl
    | true =>
      obtain ⟨h1, h2⟩ := lacksKind_gap hg
      have hm : key ∈ L.ownsOf key.event := List.mem_filter.2 ⟨hk h1 h2, by simp [Ty_same_self]⟩
      have : ((L.ownsOf key.event).findIdx? (·.same key)).isSome = true := by
        simpa [List.findIdx?_isSome, List.any_eq_true] using ⟨key, hm, OwnKey.same_self key⟩
      simp [hn] at this
  · obtain ⟨x, hx, hxs⟩ := mem_of_findIdx hk'
    obtain rfl := OwnKey.eq_of_same hxs
    have hf : Layout.HasWiths L (fun _ _ => True) x.fields :=
      hasWithss_mem hd.1.1 _ (List.mem_append_right _ (List.mem_map_of_mem hx))
    have ha : (L.find? (.tuple x.answer.Γ)).isSome = true := by
      cases x <;> exact hf.2.1.2
    obtain ⟨da, hda⟩ := tupleD_of_find ha
    simp only [hda]; trivial

end

section
variable {P : List AnySite} {ds : List (String × ExternalDeclaredV)}

theorem declared_command {n : String} {i o j : Ty} (hd : Declares ds (.externalCommand (some n) i o j)) :
    ∃ x, (x, DeclaredV.externalCommand n i o j) ∈ ds := by
  obtain ⟨n', hn, hany⟩ := hd
  obtain rfl : n = n' := Option.some.inj hn
  obtain ⟨⟨x, d⟩, hxd, hp⟩ := List.any_eq_true.1 hany
  simp only [HandleSite.declaredBy, Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨hk, hn⟩, ht⟩ := hp
  cases d <;> simp [DeclaredV.kind, HandleSite.kind] at hk
  simp only [DeclaredV.name] at hn; subst hn
  have he := eq_of_sames ht
  simp only [DeclaredV.types, HandleSite.types, List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  exact ⟨x, hxd⟩

theorem declared_query {n : String} {i o : Ty} (hd : Declares ds (.externalQuery (some n) i o)) :
    ∃ x f, (x, DeclaredV.externalQuery n i o f) ∈ ds := by
  obtain ⟨n', hn, hany⟩ := hd
  obtain rfl : n = n' := Option.some.inj hn
  obtain ⟨⟨x, d⟩, hxd, hp⟩ := List.any_eq_true.1 hany
  simp only [HandleSite.declaredBy, Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨hk, hn⟩, ht⟩ := hp
  cases d <;> simp [DeclaredV.kind, HandleSite.kind] at hk
  rename_i n0 i' o' f
  simp only [DeclaredV.name] at hn; subst hn
  have he := eq_of_sames ht
  simp only [DeclaredV.types, HandleSite.types, List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨x, f, hxd⟩

/-- A request to a declared external command with an `on_answer` the program writes is one of the request shapes. -/
theorem requestCommand_shape {n : String} {i o j e : Ty} {oa : ClosureCode}
    (hd : Declares ds (.externalCommand (some n) i o j)) (ho : ClosOk P (.fn [Ty.result o j] (.list e)) oa)
    (hdata : (Ty.tuple [i, .tuple [], .tuple oa.key.Γ]).isData = true) :
    ∃ sh ∈ requestShapesAt ds e P, sh.key = ⟨e, n, i, o, some j, .command, oa.key⟩ := by
  obtain ⟨x, hx⟩ := declared_command hd
  obtain ⟨⟨site, Γ⟩, env⟩ := oa
  obtain ⟨⟨aΓ, a⟩, hs, hsite, hΓ⟩ := ho
  simp only at hsite hΓ hdata ⊢
  subst hsite hΓ
  refine ⟨⟨x, n, i, o, some j, .command, aΓ, a, hdata⟩, ?_, rfl⟩
  simp only [requestShapesAt, List.mem_flatMap]
  refine ⟨_, hx, ?_⟩
  simp only [List.mem_filterMap]
  exact ⟨⟨aΓ, a⟩, hs, by simp [Ensures.capturedΓ, hdata]⟩

/-- A request to a declared external query with an `ensures` and an `on_answer` the program writes is one of the
request shapes. -/
theorem requestQuery_shape {n : String} {i o e : Ty} {ens oa : ClosureCode}
    (hd : Declares ds (.externalQuery (some n) i o)) (hens : ClosOk P (.fn [i, o] Ty.rules) ens)
    (ho : ClosOk P (.fn [o] (.list e)) oa) (hdata : (Ty.tuple [i, .tuple ens.key.Γ, .tuple oa.key.Γ]).isData = true) :
    ∃ sh ∈ requestShapesAt ds e P, sh.key = ⟨e, n, i, o, none, .query ens.key, oa.key⟩ := by
  obtain ⟨x, f, hx⟩ := declared_query hd
  obtain ⟨⟨site, Γ⟩, env⟩ := oa
  obtain ⟨⟨esite, Γe⟩, eenv⟩ := ens
  obtain ⟨⟨aΓ, a⟩, hs, hsite, hΓ⟩ := ho
  obtain ⟨⟨eΓ, es⟩, hes, hesite, heΓ⟩ := hens
  simp only at hsite hΓ hdata hesite heΓ ⊢
  subst hsite hΓ hesite heΓ
  refine ⟨⟨x, n, i, o, none, .query ⟨eΓ, es⟩, aΓ, a, hdata⟩, ?_, rfl⟩
  simp only [requestShapesAt, List.mem_flatMap]
  refine ⟨_, hx, ?_⟩
  exact List.mem_flatMap.2 ⟨⟨eΓ, es⟩, hes, List.mem_filterMap.2 ⟨⟨aΓ, a⟩, hs, by simp [Ensures.capturedΓ, hdata]⟩⟩

end

section
variable {L : Layout} {P : List AnySite} {ds : List (String × ExternalDeclaredV)} {H : List HandleSite}

theorem avail_bool : Avail L Ty.bool := fun _ => trivial

theorem collD_bag (hL : SortedLayout L) {a : Ty} (h : Avail L (.bag a)) :
    Sound (fun r => L.find? (.bag a) = some (r.1, r.2.1) ∧ Got L (.bag a)) (collD L (.bag a) [a]) :=
  collD_sound hL h fun h => ⟨h.2.2, h.2.1⟩

theorem collD_list (hL : SortedLayout L) {a : Ty} (h : Avail L (.list a)) :
    Sound (fun r => L.find? (.list a) = some (r.1, r.2.1) ∧ Got L (.list a)) (collD L (.list a) [a]) :=
  collD_sound hL h fun h => ⟨h.2.2, h.2.1⟩

theorem collD_table (hL : SortedLayout L) {k v : Ty} (h : Avail L (.table k v)) :
    Sound (fun r => L.find? (.table k v) = some (r.1, r.2.1) ∧ Got L (.table k v)) (collD L (.table k v) [k, v]) :=
  collD_sound hL h fun h => ⟨h.2.2.2, h.2.2.1⟩

theorem lookupCode_sound (hL : SortedLayout L) {k v : Ty} (t : Term) (key : TTerm (L.sort k)) (h : Avail L (.table k v)) :
    Sound (fun _ => Got L (.table k v)) (lookupCode L k v t key) := by
  unfold lookupCode
  refine sound_bind (collD_table hL h) fun _ hr =>
    sound_bind (eqFn_sound hL k (avail_of_got (got_table hr.2).1)) fun _ _ => ?_
  obtain ⟨dv, hdv⟩ := defaultSE_ok hL (got_table hr.2).2.1
  simp only [hdv]; exact hr.2

theorem pickCode_sound (hL : SortedLayout L) (lt : TTerm .int → TTerm .int → TTerm .bool) {a : Ty} (b : Term) {f : Code L (.fn [a] .int)}
    (hb : Avail L (.bag a)) (hf : CodeOk L P ds H (.fn [a] .int) f) (hr : Avail L (Ty.result a Ty.pickError)) :
    Sound (fun _ => True) (pickCode L lt a b f) := by
  unfold pickCode
  refine sound_bind (collD_bag hL hb) fun _ hc => ?_
  have ha := (got_bag hc.2).1
  refine sound_bind (slotTerms_sound1 hf ha avail_int _) fun _ _ => ?_
  obtain ⟨dv, hdv⟩ := defaultSE_ok hL ha
  refine sound_bind_ok hdv ?_
  have hres : L.Has (Ty.result a Ty.pickError) :=
    hr (by simp [Ty.result, Ty.pickError, Ty.sorted, Ty.sorteds, Ty.sortedss, ha.2])
  have hpe : Avail L (.adt 4 [] [[], []]) := fun _ => hres.1.2.1.1
  refine sound_bind (adtCtor_sound hr _ _) fun _ _ => ?_
  refine sound_bind (adtCtor_sound hpe _ _) fun _ _ => sound_bind (adtCtor_sound hr _ _) fun _ _ => ?_
  refine sound_bind (adtCtor_sound hpe _ _) fun _ _ => sound_bind (adtCtor_sound hr _ _) fun _ _ => ?_
  trivial

end

section
variable {L : Layout} {P : List AnySite} {ds : List (String × ExternalDeclaredV)} {H : List HandleSite}

theorem avail_date {u : TimeUnit} : Avail L (.point u) := fun _ => trivial

theorem ok_length {p : Prim} {args : List Ty} (h : p.ok args = true) : args.length = p.sig.tvars.length := by
  simp only [Prim.ok, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1

/-- The code of every built-in but the handle-making ones (which only a call with a literal name makes) has no gap
behind it. -/
theorem primCode_sound (hC : Covers L P ds) (p : Prim) (args : List Ty) (h : p.ok args = true)
    (hp : handleOf p args none = none) (hany : p.sends = true → (⟨none, none⟩ : SendSite).Covered L P H) :
    Sound (fun c => CodeOk L P ds H (p.ty.inst args) c) (primCode L p args h) := by
  have hL := hC.sorted
  match p, args, h with
  | .length, _, _ => intro _ _ _; exact avail_int
  | .dateFromEpochDay, _, _ | .dateAddDays, _, _ => intro _ _ _; exact avail_date
  | .dateDaysBetween, _, _ => intro _ _ _; exact avail_int
  | .durationMilliseconds, _, _ | .durationSeconds, _, _ | .durationMinutes, _, _ | .durationHours, _, _
  | .durationToMilliseconds, _, _ | .durationAdd, _, _ => intro _ _ _; exact avail_int
  | .instantAdd, _, _ => intro _ _ _; exact avail_date
  | .instantDiff, _, _ => intro _ _ _; exact avail_int
  | .instantIsBefore, _, _ | .instantIsAfter, _, _ => intro _ _ _; exact avail_bool
  | .require, args, _ =>
    intro ⟨holds, rej, next, ()⟩ ⟨_, _, hn, _⟩ hr
    exact sound_bind (hn () trivial hr) fun _ _ => sound_bind sound_termE fun _ _ =>
      sound_bind (adtCtor_sound hr _ _) fun _ _ => hr
  | .bagSize, args, _ =>
    intro ⟨b, ()⟩ ⟨hb, _⟩ _
    exact sound_bind (collD_bag hL hb) fun _ _ => avail_int
  | .bagFilter, args, _ =>
    intro ⟨b, f, ()⟩ ⟨hb, hf, _⟩ _
    exact sound_bind (collD_bag hL hb) fun _ hc =>
      sound_bind (slotTerms_sound1 hf (got_bag hc.2).1 avail_bool _) fun _ _ => hb
  | .bagCount, args, _ =>
    intro ⟨b, f, ()⟩ ⟨hb, hf, _⟩ _
    exact sound_bind (collD_bag hL hb) fun _ hc =>
      sound_bind (slotTerms_sound1 hf (got_bag hc.2).1 avail_bool _) fun _ _ => avail_int
  | .bagSum, args, _ =>
    intro ⟨b, f, ()⟩ ⟨hb, hf, _⟩ _
    exact sound_bind (collD_bag hL hb) fun _ hc =>
      sound_bind (slotTerms_sound1 hf (got_bag hc.2).1 avail_int _) fun _ _ => avail_int
  | .bagMap, args, _ =>
    intro ⟨b, f, ()⟩ ⟨hb, hf, _⟩ hr
    refine sound_bind (collD_bag hL hb) fun _ hc => ?_
    have hr' : Avail L (.bag ((Ty.param 1).inst args)) := hr
    have hrb : Avail L ((Ty.param 1).inst args) := fun hs => (hr' (by simpa [Ty.sorted] using hs)).1
    exact sound_bind (slotTerms_sound1 hf (got_bag hc.2).1 hrb _) fun _ _ =>
      sound_bind (collOf_sound hL _ hr (fun h => ⟨h.2.2, h.2.1⟩) fun h => by simpa using (got_bag h).1) fun _ _ => hr
  | .bagAny, args, _ =>
    intro ⟨b, f, ()⟩ ⟨hb, hf, _⟩ _
    exact sound_bind (collD_bag hL hb) fun _ hc =>
      sound_bind (slotTerms_sound1 hf (got_bag hc.2).1 avail_bool _) fun _ _ => avail_bool
  | .bagAll, args, _ =>
    intro ⟨b, f, ()⟩ ⟨hb, hf, _⟩ _
    exact sound_bind (collD_bag hL hb) fun _ hc =>
      sound_bind (slotTerms_sound1 hf (got_bag hc.2).1 avail_bool _) fun _ _ => avail_bool
  | .bagInsert, args, _ =>
    intro ⟨b, x, ()⟩ ⟨hb, _, _⟩ _
    exact sound_bind (collD_bag hL hb) fun _ _ => sound_bind sound_sortedE fun _ _ => hb
  | .bagContains, args, _ =>
    intro ⟨b, x, ()⟩ ⟨hb, _, _⟩ _
    exact sound_bind (collD_bag hL hb) fun _ hc =>
      sound_bind (eqFn_sound hL _ (avail_of_got (got_bag hc.2).1)) fun _ _ =>
        sound_bind sound_sortedE fun _ _ => avail_bool
  | .bagMinBy, args, _ =>
    intro ⟨b, f, ()⟩ ⟨hb, hf, _⟩ hr
    exact sound_mono (pickCode_sound hL _ (TTerm.raw b) hb hf hr) fun _ _ => hr
  | .bagMaxBy, args, _ =>
    intro ⟨b, f, ()⟩ ⟨hb, hf, _⟩ hr
    exact sound_mono (pickCode_sound hL _ (TTerm.raw b) hb hf hr) fun _ _ => hr
  | .tableNew, args, _ =>
    intro () _ hr
    refine sound_bind (collD_table hL hr) fun _ hc => ?_
    obtain ⟨S, hS⟩ := emptySlots_ok hL (item := [(Ty.param 0).inst args, (Ty.param 1).inst args]) (by
      have := got_table hc.2
      intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> first | exact this.1 | exact this.2.1) (_ : Nat)
    exact sound_bind_ok hS hr
  | .tableSize, args, _ =>
    intro ⟨t, ()⟩ ⟨ht, _⟩ _
    exact sound_bind (collD_table hL ht) fun _ _ => avail_int
  | .tableFilter, args, _ =>
    intro ⟨t, f, ()⟩ ⟨ht, hf, _⟩ _
    exact sound_bind (collD_table hL ht) fun _ hc =>
      sound_bind (slotTerms_sound2 hf (got_table hc.2).1 (got_table hc.2).2.1 avail_bool _) fun _ _ => ht
  | .tableMap, args, _ =>
    intro ⟨t, f, ()⟩ ⟨ht, hf, _⟩ hr
    refine sound_bind (collD_table hL ht) fun _ hc => ?_
    have hk := (got_table hc.2).1
    have hr' : Avail L (.table ((Ty.param 0).inst args) ((Ty.param 2).inst args)) := hr
    have hrw : Avail L ((Ty.param 2).inst args) := fun hs => (hr' (by simp [Ty.sorted, hk.2, hs])).2.1
    exact sound_bind (slotTerms_sound2 hf hk (got_table hc.2).2.1 hrw _) fun _ _ =>
      sound_bind (collOf_sound hL _ hr (fun h => ⟨h.2.2.2, h.2.2.1⟩)
        fun h => by have := got_table h; simp [this.1, this.2.1]) fun _ _ => hr
  | .tableKeys, args, _ =>
    intro ⟨t, ()⟩ ⟨ht, _⟩ hr
    exact sound_bind (collD_table hL ht) fun _ _ =>
      sound_mono (collOf_sound hL _ hr (fun h => ⟨h.2.2, h.2.1⟩) fun h => by simpa using (got_bag h).1) fun _ _ => hr
  | .tableValues, args, _ =>
    intro ⟨t, ()⟩ ⟨ht, _⟩ hr
    exact sound_bind (collD_table hL ht) fun _ _ =>
      sound_mono (collOf_sound hL _ hr (fun h => ⟨h.2.2, h.2.1⟩) fun h => by simpa using (got_bag h).1) fun _ _ => hr
  | .tableCount, args, _ =>
    intro ⟨t, f, ()⟩ ⟨ht, hf, _⟩ _
    exact sound_bind (collD_table hL ht) fun _ hc =>
      sound_bind (slotTerms_sound2 hf (got_table hc.2).1 (got_table hc.2).2.1 avail_bool _) fun _ _ => avail_int
  | .tableAny, args, _ =>
    intro ⟨t, f, ()⟩ ⟨ht, hf, _⟩ _
    exact sound_bind (collD_table hL ht) fun _ hc =>
      sound_bind (slotTerms_sound2 hf (got_table hc.2).1 (got_table hc.2).2.1 avail_bool _) fun _ _ => avail_bool
  | .tableAll, args, _ =>
    intro ⟨t, f, ()⟩ ⟨ht, hf, _⟩ _
    exact sound_bind (collD_table hL ht) fun _ hc =>
      sound_bind (slotTerms_sound2 hf (got_table hc.2).1 (got_table hc.2).2.1 avail_bool _) fun _ _ => avail_bool
  | .tableRemove, args, _ =>
    intro ⟨t, key, ()⟩ ⟨ht, _, _⟩ _
    exact sound_bind (collD_table hL ht) fun _ hc =>
      sound_bind (eqFn_sound hL _ (avail_of_got (got_table hc.2).1)) fun _ _ => sound_bind sound_sortedE fun _ _ => ht
  | .tableInsert, args, _ =>
    intro ⟨t, key, val, ()⟩ ⟨ht, _, _, _⟩ _
    exact sound_bind (collD_table hL ht) fun _ hc =>
      sound_bind (eqFn_sound hL _ (avail_of_got (got_table hc.2).1)) fun _ _ => sound_bind sound_sortedE fun _ _ =>
        sound_bind sound_sortedE fun _ _ => ht
  | .bagFromList, args, _ =>
    intro ⟨items, ()⟩ ⟨hi, _⟩ hr
    exact sound_bind (collD_list hL hi) fun _ _ =>
      sound_mono (collOf_sound hL _ hr (fun h => ⟨h.2.2, h.2.1⟩) fun h => by simpa using (got_bag h).1) fun _ _ => hr
  | .tableFromList, args, _ =>
    intro ⟨pairs, ()⟩ ⟨hpr, _⟩ hr
    refine sound_bind (collD_table hL hr) fun _ hc => sound_bind (collD_list hL hpr) fun _ hl => ?_
    refine sound_bind (eqFn_sound hL _ (avail_of_got (got_table hc.2).1)) fun _ _ =>
      sound_bind (tupleD_sound hL (avail_of_got (got_list hl.2).1)) fun _ _ => ?_
    obtain ⟨S, hS⟩ := emptySlots_ok hL (item := [(Ty.param 0).inst args, (Ty.param 1).inst args]) (by
      have := got_table hc.2
      intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> first | exact this.1 | exact this.2.1) (_ : Nat)
    exact sound_bind_ok hS hr
  | .tableGet, args, _ =>
    intro ⟨t, key, ()⟩ ⟨ht, _, _⟩ hr
    refine sound_bind sound_sortedE fun _ _ => sound_bind (lookupCode_sound hL (TTerm.raw t) _ ht) fun _ hc => ?_
    have hr' : Avail L (Ty.result ((Ty.param 1).inst args) Ty.nil) := hr
    have hres : L.Has (Ty.result ((Ty.param 1).inst args) Ty.nil) :=
      hr' (by simp [Ty.result, Ty.nil, Ty.sorted, Ty.sorteds, Ty.sortedss, (got_table hc).2.1.2])
    have hnil : Avail L Ty.nil := fun _ => hres.1.2.1.1
    exact sound_bind (adtCtor_sound hr _ _) fun _ _ => sound_bind (adtCtor_sound hnil _ _) fun _ _ =>
      sound_bind (adtCtor_sound hr _ _) fun _ _ => hr
  | .tableLookup, args, _ =>
    intro ⟨t, key, rej, next, ()⟩ ⟨ht, _, _, hn, _⟩ hr
    refine sound_bind sound_sortedE fun _ _ => sound_bind (lookupCode_sound hL (TTerm.raw t) _ ht) fun _ hc => ?_
    refine sound_bind sound_need_unencodable fun fc hfc => ?_
    exact sound_bind (hn (fc, ()) ⟨codeOk_ofTerm ((Code.ofSorted?_eq _ _).symm.trans hfc) (avail_of_got (got_table hc).2.1), trivial⟩ hr) fun _ _ =>
      sound_bind sound_termE fun _ _ => sound_bind (adtCtor_sound hr _ _) fun _ _ => hr
  | .fresh, _, _ =>
    intro ⟨st, ix, ()⟩ _ hr
    exact sound_bind (foundOf_sound hL hr fun h => h) fun _ _ => hr
  | .outsideId, _, _ =>
    intro ⟨nm, ()⟩ _ hr
    exact sound_bind (foundOf_sound hL hr fun h => h) fun _ _ => hr
  | .externalCommand, args, h => match args, ok_length h with | [_, _, _], _ => simp [handleOf] at hp
  | .externalQuery, args, h => match args, ok_length h with | [_, _], _ => simp [handleOf] at hp
  | .command, args, h => match args, ok_length h with | [_, _, _, _, _], _ => simp [handleOf] at hp
  | .query, args, h => match args, ok_length h with | [_, _, _, _], _ => simp [handleOf] at hp
  | .requestCommand, args, _ =>
    intro ⟨name, input, oa, ()⟩ ⟨hn, _, ho, _⟩ hr
    refine sound_bind sound_termE fun it _ => sound_bind (effectT_sound hL _ it [] oa.env hr fun hs hd => ?_) fun _ _ => hr
    obtain ⟨sh, hsh, hk⟩ := requestCommand_shape hn ho hd
    rw [← hk] at hs hd ⊢
    exact hC.requests _ sh hsh hs hd
  | .requestQuery, args, _ =>
    intro ⟨⟨name, ens⟩, input, oa, ()⟩ ⟨⟨hn, he⟩, _, ho, _⟩ hr
    refine sound_bind sound_termE fun it _ =>
      sound_bind (effectT_sound hL _ it ens.env oa.env hr fun hs hd => ?_) fun _ _ => hr
    obtain ⟨sh, hsh, hk⟩ := requestQuery_shape hn he ho hd
    rw [← hk] at hs hd ⊢
    exact hC.requests _ sh hsh hs hd
  | .sendCommand, args, _ =>
    intro ⟨name, input, oa, ()⟩ ⟨hn, _, ho, _⟩ hr
    refine sound_bind sound_termE fun _ _ =>
      sound_bind (ownT_sound hL _ _ oa.env hr fun hs hd => ?_) fun _ _ => hr
    obtain ⟨s, hs', hsite, hΓ⟩ := ho
    obtain ⟨⟨site, Γ⟩, env⟩ := oa
    simp only at hsite hΓ hs hd ⊢
    subst hsite hΓ
    exact (hany rfl).1 name _ _ _ _ _ hn s hs' hs hd
  | .sendQuery, args, _ =>
    intro ⟨name, input, oa, ()⟩ ⟨hn, _, ho, _⟩ hr
    refine sound_bind sound_termE fun _ _ =>
      sound_bind (ownT_sound hL _ _ oa.env hr fun hs hd => ?_) fun _ _ => hr
    obtain ⟨s, hs', hsite, hΓ⟩ := ho
    obtain ⟨⟨site, Γ⟩, env⟩ := oa
    simp only at hsite hΓ hs hd ⊢
    subst hsite hΓ
    exact (hany rfl).2 name _ _ _ _ _ hn s hs' hs hd
  | .spec, _, _ | .service, _, _ | .eraseService, _, _ | .machine, _, _ | .eraseMachine, _, _ | .timers, _, _ | .noTimers, _, _ | .lateByAtMost, _, _
  | .noBound, _, _ | .reaction, _, _
  | .external, _, _ | .source, _, _ | .declareCommand, _, _ | .declareQuery, _, _ | .declareSource, _, _ | .declareExternalCommand, _, _
  | .declareExternalQuery, _, _ | .subscribe, _, _ | .model, _, _ | .scope, _, _ | .values, _, _ | .explore, _, _ | .commandInput, _, _
  | .queryInput, _, _ | .sourceInput, _, _ | .externalCommandInput, _, _ | .externalQueryInput, _, _ | .ints, _, _ | .strings, _, _ | .dates, _, _ | .outsideIds, _, _ | .budgetQuestions, _, _ | .budgetScriptBytes, _, _ | .budgetLargestScriptBytes, _, _ | .budgetStates, _, _ | .budgetTransitions, _, _ | .budgetUndecided, _, _ | .bound, _, _ | .tableField, _, _ | .bagField, _, _ | .listField, _, _ | .machineInstances, _, _ | .response, _, _
  | .scenario, _, _ | .stepCommand, _, _ | .stepQuery, _, _ | .stepWait, _, _ | .stepTimer, _, _ | .stepAnswerCommand, _, _
  | .stepAnswerQuery, _, _ | .stepEvent, _, _ | .fromMachine, _, _ | .fromReaction, _, _
  | .stepCommandThen, _, _ => rfl

end

section
variable {L : Layout} {P : List AnySite} {ds : List (String × ExternalDeclaredV)} {H : List HandleSite}

/-- A handle the program makes is one `H` lists, with a literal name, and an external's is declared in `ds`. -/
def HandleOk (ds : List (String × ExternalDeclaredV)) (H : List HandleSite) (h : HandleSite) : Prop :=
  h ∈ H ∧ h.name.isSome = true ∧ (h.kind.isExternal = true → Declares ds h)

theorem lit?_eq {G Γ : List Ty} {t : Ty} {e : Expr G Γ t} {n : String} (h : e.lit? = some n) :
    ∃ (ht : t = .str) (s : Str), s.1 = n ∧ ht ▸ e = .str s := by
  cases e <;> simp [ExprAt.lit?] at h
  subst h; exact ⟨rfl, _, rfl, rfl⟩

/-- A call that makes a handle with a literal name, which check found declared or listed, codes it by that name. -/
theorem handleCall_sound {G Γ ps : List Ty} {r : Ty} (gs : Encs L G) (σ : Codes L Γ) (f : Expr G Γ (.fn ps r))
    (args : Exprs G Γ ps) {h : HandleSite} (hh : handleAt f args = some h) (hok : HandleOk ds H h)
    (hargs : Sound (fun p => CodesOk L P ds H ps p.1) (encodes L gs args σ)) :
    Sound (fun p => CodeOk L P ds H r p.1) (encode L gs (.call f args) σ) := by
  unfold handleAt at hh
  simp only at hh
  split at hh
  · rename_i p ts hp args
    cases p <;> try (simp [handleOf] at hh; done)
    case externalCommand =>
      obtain ⟨a, b, c, rfl⟩ : ∃ a b c, ts = [a, b, c] := by
        match ts, ok_length hp with | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
      rcases args with _ | ⟨e, rest⟩
      simp only [handleOf, Option.some.injEq] at hh
      subst hh
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hok.2.1
      obtain ⟨ht, n, rfl, he⟩ := lit?_eq hn
      have he' : e = .str n := he
      subst he'
      simp only [encode, encodes] at hargs ⊢
      simp only [primCode, bind, Except.bind, pure, Except.pure] at hargs ⊢
      revert hargs
      generalize encodes L gs rest σ = X
      intro hargs
      cases X with
      | error => exact hargs
      | ok v => exact hok.2.2 rfl
    case externalQuery =>
      obtain ⟨a, b, rfl⟩ : ∃ a b, ts = [a, b] := by
        match ts, ok_length hp with | [a, b], _ => exact ⟨a, b, rfl⟩
      rcases args with _ | ⟨e, rest⟩
      simp only [handleOf, Option.some.injEq] at hh
      subst hh
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hok.2.1
      obtain ⟨ht, n, rfl, he⟩ := lit?_eq hn
      have he' : e = .str n := he
      subst he'
      simp only [encode, encodes] at hargs ⊢
      simp only [primCode, bind, Except.bind, pure, Except.pure] at hargs ⊢
      revert hargs
      generalize encodes L gs rest σ = X
      intro hargs
      cases X with
      | error => exact hargs
      | ok v => exact ⟨hok.2.2 rfl, hargs.2.1⟩
    case command =>
      obtain ⟨a, b, c, d, k, rfl⟩ : ∃ a b c d k, ts = [a, b, c, d, k] := by
        match ts, ok_length hp with | [a, b, c, d, k], _ => exact ⟨a, b, c, d, k, rfl⟩
      rcases args with _ | ⟨e, rest⟩
      simp only [handleOf, Option.some.injEq] at hh
      subst hh
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hok.2.1
      obtain ⟨ht, n, rfl, he⟩ := lit?_eq hn
      have he' : e = .str n := he
      subst he'
      simp only [encode, encodes] at hargs ⊢
      simp only [primCode, bind, Except.bind, pure, Except.pure] at hargs ⊢
      revert hargs
      generalize encodes L gs rest σ = X
      intro hargs
      cases X with
      | error => exact hargs
      | ok v => exact hok.1
    case query =>
      obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, ts = [a, b, c, d] := by
        match ts, ok_length hp with | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
      rcases args with _ | ⟨e, rest⟩
      simp only [handleOf, Option.some.injEq] at hh
      subst hh
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hok.2.1
      obtain ⟨ht, n, rfl, he⟩ := lit?_eq hn
      have he' : e = .str n := he
      subst he'
      simp only [encode, encodes] at hargs ⊢
      simp only [primCode, bind, Except.bind, pure, Except.pure] at hargs ⊢
      revert hargs
      generalize encodes L gs rest σ = X
      intro hargs
      cases X with
      | error => exact hargs
      | ok v => exact hok.1
  · simp at hh

end

section
variable {L : Layout} {P : List AnySite} {ds : List (String × ExternalDeclaredV)} {H : List HandleSite}

theorem lacks_of_avail {t : Ty} (ha : Avail L t) (hn : L.find? t = none) (hf : L.Has t → (L.find? t).isSome = true) :
    (lacks t).isLayout = false := by
  cases hg : (lacks t).isLayout with
  | false => rfl
  | true => have := hf (ha (lacks_gap hg)); simp [hn] at this

theorem codeOk_ite {r : Ty} {m : TTerm .bool} {a b c : Code L r} (h : Code.ite? r m a b = some c) (ha : CodeOk L P ds H r a) :
    CodeOk L P ds H r c := by
  simp only [Code.ite?_eq, Option.bind_eq_bind] at h
  cases hx : Code.term? r a with
  | none => simp [hx] at h
  | some x =>
    cases hy : Code.term? r b with
    | none => simp [hx, hy] at h
    | some y =>
      simp only [hx, hy, Option.bind_some] at h
      exact codeOk_ofTerm h (avail_of_term hx ha)

theorem handleOf_name {p : Prim} {ts : List Ty} {h : HandleSite} (hh : handleOf p ts none = some h) : h.name = none := by
  unfold handleOf at hh
  split at hh <;> simp only [Option.some.injEq, reduceCtorEq] at hh <;> subst hh <;> rfl

variable {G : List Ty} (D : Defs G) (gs : Encs L G)

/-- The globals of `D` at the positions `is` make handles check accepted and covered sends, and have codes with no gap
behind them for the handles `H` and for any fewer that still hold the handles each makes: a send that names a
global's handle names one that global makes. -/
def GlobsOk (L : Layout) (P : List AnySite) (ds : List (String × ExternalDeclaredV)) (H : List HandleSite) {G : List Ty}
    (D : Defs G) (gs : Encs L G) (is : List Nat) : Prop :=
  ∀ {u : Ty} (w : Var G u), w.idx ∈ is →
    (∀ h ∈ D.usesAt handlesC w.idx, HandleOk ds H h) ∧ (∀ x ∈ D.usesAt sendsC w.idx, x.Covered L P H) ∧
    ∀ H' : List HandleSite, (∀ h ∈ H', h ∈ H) → (∀ h ∈ D.usesAt handlesC w.idx, h ∈ H') →
      Sound (fun p => CodeOk L P ds H' u p.1) (w.enc gs)

theorem sendAt_prim {Γ ps : List Ty} {r : Ty} {f : Expr G Γ (.fn ps r)} {args : Exprs G Γ ps} {w : SendSite}
    (h : sendAt D f args = some w) : sendPrim f = true ∧
      w = ⟨(args.globalCallAt? 0).map (D.usesAt handlesC), args.closeSiteAt? 2⟩ := by
  unfold sendAt at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

/-- A call of a global with no arguments has a code that holds only handles that global makes. -/
theorem globalCall_code {Γ : List Ty} {t : Ty} (σ : Codes L Γ) (n : Expr G Γ t) {i : Nat}
    (hi : n.globalCall? = some i) (hg : GlobsOk L P ds H D gs n.globals) (ha : Avail L t) :
    Sound (fun p => CodeOk L P ds (D.usesAt handlesC i) t p.1) (encode L gs n σ) := by
  unfold ExprAt.globalCall? at hi
  split at hi
  · rename_i v
    cases hi
    have h := hg v (by simp [ExprAt.globals, ExprsAt.globals])
    simp only [encode, encodes]
    refine sound_bind (h.2.2 _ (fun x hx => (h.1 x hx).1) fun _ hx => hx) fun ⟨sf, c1⟩ hf => sound_bind_ok rfl ?_
    exact sound_bind (hf _ trivial ha) fun _ hr => hr
  · cases hi

/-- A kept function written in place has a code at its site. -/
theorem closeSite_code {Γ : List Ty} {u : Ty} (σ : Codes L Γ) (oa : Expr G Γ (.dsl .closure [u])) {s : SiteId}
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
      cases hn : Codes.terms? _ ss <;> simp [need, hn] at hp
      subst hp; rfl
  · cases hs

theorem sitesOf_filter {P : List AnySite} {t : Ty} {x : (Γ : List Ty) × DataSite Γ t} (hx : x ∈ sitesOf P t)
    (s : SiteId) (he : x.2.site = s) : x ∈ sitesOf (P.filter (·.source.site == s)) t :=
  mem_sitesOf.2 (List.mem_filter.2 ⟨mem_sitesOf.1 hx, by simpa using he⟩)

theorem ExprAt.tys_head {G Γ : List Ty} {t : Ty} (e : Expr G Γ t) : t ∈ ExprAt.tys e := by
  cases e <;> simp [ExprAt.tys]

theorem encodes_cons_ok {Γ ts : List Ty} {t : Ty} {e : Expr G Γ t} {es : Exprs G Γ ts} {σ : Codes L Γ}
    {x : Codes L (t :: ts) × Term} (h : encodes L gs (.cons e es) σ = .ok x) :
    ∃ a b, encode L gs e σ = .ok a ∧ encodes L gs es σ = .ok b ∧ x.1 = (a.1, b.1) := by
  simp only [encodes, bind, Except.bind] at h
  cases ha : encode L gs e σ with
  | error => simp [ha] at h
  | ok a =>
    cases hb : encodes L gs es σ with
    | error => simp [ha, hb] at h
    | ok b =>
      simp only [ha, hb, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨a, b, rfl, rfl, rfl⟩

theorem sound_and_ok {α : Type} {p q : α → Prop} {x : Except EncodeGap α} (hp : Sound p x) (hq : ∀ a, x = .ok a → q a) :
    Sound (fun a => p a ∧ q a) x := by
  cases x with
  | error => exact hp
  | ok a => exact ⟨hp, hq a rfl⟩

/-- A send has a code with no layout gap behind it where the layout covers it: its handle is one it can name and its
`on_answer` at a site it can be at. -/
theorem sendCall_sound (hC : Covers L P ds) {Γ ps : List Ty} {r : Ty} (σ : Codes L Γ) (f : Expr G Γ (.fn ps r))
    (args : Exprs G Γ ps) {w : SendSite} (hsa : sendAt D f args = some w) (hw : w.Covered L P H)
    (hg : GlobsOk L P ds H D gs args.globals) (htys : ∀ u ∈ ExprsAt.tys args, Avail L u)
    (hargs : Sound (fun p => CodesOk L P ds H ps p.1) (encodes L gs args σ)) (hr : Avail L r) :
    Sound (fun p => CodeOk L P ds H r p.1) (encode L gs (.call f args) σ) := by
  have hL := hC.sorted
  obtain ⟨hsp, rfl⟩ := sendAt_prim D hsa
  unfold sendPrim at hsp
  split at hsp
  · rename_i p ts hp
    cases p <;> simp only [Prim.sends, Bool.false_eq_true] at hsp
    case sendCommand =>
      rcases args with _ | ⟨n, _ | ⟨i, _ | ⟨oa, _ | ⟨_, _⟩⟩⟩⟩
      simp only [ExprsAt.globalCallAt?, ExprsAt.closeSiteAt?] at hw
      simp only [encode, primCode]
      refine sound_bind_ok rfl ?_
      refine sound_bind (sound_and_ok hargs fun a h => h) fun ⟨ss, c2⟩ ⟨hss, heq⟩ => ?_
      obtain ⟨name, input, oaC, ⟨⟩⟩ := ss
      obtain ⟨an, b1, hn_eq, hb1, he1⟩ := encodes_cons_ok gs heq
      obtain ⟨_, b2, _, hb2, he2⟩ := encodes_cons_ok gs hb1
      obtain ⟨ao, _, ho_eq, _, he3⟩ := encodes_cons_ok gs hb2
      rw [he2, he3] at he1
      have hname : name = an.1 := congrArg Prod.fst he1
      have hoa : oaC = ao.1 := congrArg (fun x => x.2.2.1) he1
      obtain ⟨hn, -, ho, -⟩ := hss
      obtain ⟨s, hs', hsite, hΓ⟩ := ho
      have hsIn : s ∈ sitesOf (SendSite.sitesIn
          ⟨Option.map (D.usesAt handlesC) n.globalCall?, oa.closeSite?⟩ P) _ := by
        cases hcs : oa.closeSite? with
        | none => simpa [SendSite.sitesIn, hcs] using hs'
        | some sid =>
          simp only [SendSite.sitesIn]
          refine sitesOf_filter hs' sid (hsite.trans ?_)
          rw [hoa]
          exact closeSite_code gs σ oa hcs ao ho_eq
      refine sound_bind (p := fun x => CodeOk L P ds H (Ty.inst ts Prim.sendCommand.sig.ret) x.1) (sound_bind sound_termE fun _ _ =>
        sound_bind (ownT_sound hL _ _ oaC.env hr fun hs hd => ?_) fun _ _ => hr)
        fun _ h => h
      obtain ⟨⟨site, Γ⟩, env⟩ := oaC
      simp only at hsite hΓ hs hd ⊢
      subst hsite hΓ
      refine hw.1 name ((Ty.param 0).inst ts) _ _ _ _ ?_ s hsIn hs hd
      cases hgc : n.globalCall? with
      | none => simp only [SendSite.handlesIn, Option.map_none]; exact hn
      | some k =>
        have h1 := globalCall_code D gs σ n hgc (fun w hw => hg w (by simp [ExprsAt.globals, hw]))
          (htys _ (by simp [ExprsAt.tys, ExprAt.tys_head]))
        rw [hn_eq] at h1
        simp only [SendSite.handlesIn, Option.map_some]
        rw [hname]
        exact h1
    case sendQuery =>
      rcases args with _ | ⟨n, _ | ⟨i, _ | ⟨oa, _ | ⟨_, _⟩⟩⟩⟩
      simp only [ExprsAt.globalCallAt?, ExprsAt.closeSiteAt?] at hw
      simp only [encode, primCode]
      refine sound_bind_ok rfl ?_
      refine sound_bind (sound_and_ok hargs fun a h => h) fun ⟨ss, c2⟩ ⟨hss, heq⟩ => ?_
      obtain ⟨name, input, oaC, ⟨⟩⟩ := ss
      obtain ⟨an, b1, hn_eq, hb1, he1⟩ := encodes_cons_ok gs heq
      obtain ⟨_, b2, _, hb2, he2⟩ := encodes_cons_ok gs hb1
      obtain ⟨ao, _, ho_eq, _, he3⟩ := encodes_cons_ok gs hb2
      rw [he2, he3] at he1
      have hname : name = an.1 := congrArg Prod.fst he1
      have hoa : oaC = ao.1 := congrArg (fun x => x.2.2.1) he1
      obtain ⟨hn, -, ho, -⟩ := hss
      obtain ⟨s, hs', hsite, hΓ⟩ := ho
      have hsIn : s ∈ sitesOf (SendSite.sitesIn
          ⟨Option.map (D.usesAt handlesC) n.globalCall?, oa.closeSite?⟩ P) _ := by
        cases hcs : oa.closeSite? with
        | none => simpa [SendSite.sitesIn, hcs] using hs'
        | some sid =>
          simp only [SendSite.sitesIn]
          refine sitesOf_filter hs' sid (hsite.trans ?_)
          rw [hoa]
          exact closeSite_code gs σ oa hcs ao ho_eq
      refine sound_bind (p := fun x => CodeOk L P ds H (Ty.inst ts Prim.sendQuery.sig.ret) x.1) (sound_bind sound_termE fun _ _ =>
        sound_bind (ownT_sound hL _ _ oaC.env hr fun hs hd => ?_) fun _ _ => hr)
        fun _ h => h
      obtain ⟨⟨site, Γ⟩, env⟩ := oaC
      simp only at hsite hΓ hs hd ⊢
      subst hsite hΓ
      refine hw.2 name ((Ty.param 0).inst ts) _ _ _ _ ?_ s hsIn hs hd
      cases hgc : n.globalCall? with
      | none => simp only [SendSite.handlesIn, Option.map_none]; exact hn
      | some k =>
        have h1 := globalCall_code D gs σ n hgc (fun w hw => hg w (by simp [ExprsAt.globals, hw]))
          (htys _ (by simp [ExprsAt.tys, ExprAt.tys_head]))
        rw [hn_eq] at h1
        simp only [SendSite.handlesIn, Option.map_some]
        rw [hname]
        exact h1
  · cases hsp

mutual
/-- The expression encoder meets no layout gap: in a layout that covers the program, an expression whose node types
are available, whose kept functions are the program's sites and whose handles check accepted has a code with no gap
behind it. -/
theorem encode_sound (hC : Covers L P ds) : {Γ : List Ty} → {t : Ty} → (e : Expr G Γ t) → (σ : Codes L Γ) → CodesOk L P ds H Γ σ →
    (∀ u ∈ ExprAt.tys e, Avail L u) → (∀ s ∈ ExprAt.sites D e, s ∈ P) → (∀ h ∈ e.handles, HandleOk ds H h) →
    (∀ x ∈ ExprAt.sends D e, x.Covered L P H) → GlobsOk L P ds H D gs e.globals →
    Sound (fun p => CodeOk L P ds H t p.1) (encode L gs e σ)
  | _, _, .int _, _, _, _, _, _, _, _ => avail_int
  | _, _, .str s, _, _, _, _, _, _, _ => avail_str
  | _, _, .bool _, _, _, _, _, _, _, _ => avail_bool
  | _, _, .var v, σ, hσ, _, _, _, _, _ => codeOk_var v σ hσ
  | _, _, .global v, _, _, _, _, _, _, hg =>
    have h := hg v (by simp [ExprAt.globals])
    h.2.2 H (fun _ hx => hx) fun x hx => (h.1 x hx).1
  | _, _, .ctor v es, σ, hσ, ht, hs, hh, hR, hg => by
    simp only [encode]
    refine sound_bind (encodes_sound hC es σ hσ (fun u hu => ht u (by simp [ExprAt.tys, hu]))
      (fun s h => hs s (by simpa [ExprAt.sites] using h)) (fun h hm => hh h (by simpa [ExprAt.handles] using hm)) (fun x hx => hR x (by simpa [ExprAt.sends] using hx)) (fun w hw => hg w (by simpa [ExprAt.globals] using hw)))
      fun _ _ => sound_bind sound_need_unencodable fun _ _ => ?_
    exact sound_bind (adtCtor_sound (ht _ (by simp [ExprAt.tys])) _ _) fun _ _ => ht _ (by simp [ExprAt.tys])
  | _, _, @ExprAt.field _ _ _ i args vs ft _ k _ e, σ, hσ, ht, hs, hh, hR, hg => by
    simp only [encode]
    refine sound_bind (encode_sound hC e σ hσ (fun u hu => ht u (by simp [ExprAt.tys, hu]))
      (fun s h => hs s (by simpa [ExprAt.sites] using h)) (fun h hm => hh h (by simpa [ExprAt.handles] using hm)) (fun x hx => hR x (by simpa [ExprAt.sends] using hx)) (fun w hw => hg w (by simpa [ExprAt.globals] using hw)))
      fun ⟨x, c⟩ hx => ?_
    simp only
    split
    · exact sound_bind sound_need_unencodable fun _ hc =>
        codeOk_ofTerm ((Code.ofSorted?_eq _ _).symm.trans hc) (ht _ (by simp [ExprAt.tys]))
    · rename_i hn; exact lacks_of_avail hx hn fun h => h.2
  | _, _, @ExprAt.index _ _ _ ts e k, σ, hσ, ht, hs, hh, hR, hg => by
    simp only [encode]
    refine sound_bind (encode_sound hC e σ hσ (fun u hu => ht u (by simp [ExprAt.tys, hu]))
      (fun s h => hs s (by simpa [ExprAt.sites] using h)) (fun h hm => hh h (by simpa [ExprAt.handles] using hm)) (fun x hx => hR x (by simpa [ExprAt.sends] using hx)) (fun w hw => hg w (by simpa [ExprAt.globals] using hw)))
      fun ⟨x, c⟩ hx => ?_
    exact sound_bind (foundOf_sound hC.sorted hx fun g => g.2) fun _ _ => sound_bind sound_need_unencodable fun _ hc =>
      codeOk_ofTerm ((Code.ofSorted?_eq _ _).symm.trans hc) (ht _ (by simp [ExprAt.tys]))
  | _, _, @ExprAt.update _ _ _ i args fs e p, σ, hσ, ht, hs, hh, hR, hg => by
    simp only [encode]
    refine sound_bind (encode_sound hC e σ hσ (fun u hu => ht u (by simp [ExprAt.tys, hu]))
      (fun s h => hs s (by simp [ExprAt.sites, h])) (fun h hm => hh h (by simp [ExprAt.handles, hm])) (fun x hx => hR x (by simp [ExprAt.sends, hx])) (fun w hw => hg w (by simp [ExprAt.globals, hw])))
      fun ⟨x, c⟩ hx => ?_
    simp only
    split
    · exact sound_bind (encodePatch_sound hC p σ hσ (fun u hu => ht u (by simp [ExprAt.tys, hu]))
        (fun s h => hs s (by simp [ExprAt.sites, h])) (fun h hm => hh h (by simp [ExprAt.handles, hm])) (fun x hx => hR x (by simp [ExprAt.sends, hx])) (fun w hw => hg w (by simp [ExprAt.globals, hw]))
        (fun j => _) 0) fun _ _ => ht _ (by simp [ExprAt.tys])
    · rename_i hn; exact lacks_of_avail hx hn fun h => h.2
  | _, r, .call f args, σ, hσ, ht, hs, hh, hR, hg => by
    have hargs := encodes_sound hC args σ hσ (fun u hu => ht u (by simp [ExprAt.tys, hu]))
      (fun s h => hs s (by simp [ExprAt.sites, h]))
      (fun h hm => hh h (by simp only [ExprAt.handles]; split <;> simp [hm]))
      (fun x hx => hR x (by simp only [ExprAt.sends]; split <;> simp [hx])) (fun w hw => hg w (by simp [ExprAt.globals, hw]))
    cases hha : handleAt f args with
    | some h =>
      exact handleCall_sound gs σ f args hha (hh h (by simp [ExprAt.handles, hha])) hargs
    | none =>
      cases hsa : sendAt D f args with
      | some w =>
        exact sendCall_sound D gs hC σ f args hsa (hR w (by simp [ExprAt.sends, hsa]))
          (fun w hw => hg w (by simp [ExprAt.globals, hw])) (fun u hu => ht u (by simp [ExprAt.tys, hu])) hargs
          (ht r (by simp [ExprAt.tys]))
      | none =>
        simp only [encode]
        refine sound_bind (encode_sound hC f σ hσ (fun u hu => ht u (by simp [ExprAt.tys, hu]))
          (fun s h => hs s (by simp [ExprAt.sites, h])) (fun h hm => hh h (by simp [ExprAt.handles, hha, hm]))
          (fun x hx => hR x (by simp [ExprAt.sends, hsa, hx])) (fun w hw => hg w (by simp [ExprAt.globals, hw])))
          fun ⟨sf, c1⟩ hf => sound_bind hargs fun ⟨ss, c2⟩ hss => ?_
        exact sound_bind (hf _ (codesOk_share _ _ hss) (ht r (by simp [ExprAt.tys]))) fun _ hr => hr
  | _, _, .lam body, σ, hσ, ht, hs, hh, hR, hg => by
    simp only [encode]
    intro xs hxs _
    exact encode_sound hC body _ (codesOk_append xs σ hxs hσ) (fun u hu => ht u (by simp [ExprAt.tys, hu]))
      (fun s h => hs s (by simpa [ExprAt.sites] using h)) (fun h hm => hh h (by simpa [ExprAt.handles] using hm)) (fun x hx => hR x (by simpa [ExprAt.sends] using hx)) (fun w hw => hg w (by simpa [ExprAt.globals] using hw))
  | _, _, .let_ e body, σ, hσ, ht, hs, hh, hR, hg => by
    simp only [encode]
    refine sound_bind (encode_sound hC e σ hσ (fun u hu => ht u (by simp [ExprAt.tys, hu]))
      (fun s h => hs s (by simp [ExprAt.sites, h])) (fun h hm => hh h (by simp [ExprAt.handles, hm])) (fun x hx => hR x (by simp [ExprAt.sends, hx])) (fun w hw => hg w (by simp [ExprAt.globals, hw])))
      fun ⟨x, c⟩ hx => ?_
    exact sound_bind (encode_sound hC body _ ⟨codeOk_share _ _ hx, hσ⟩ (fun u hu => ht u (by simp [ExprAt.tys, hu]))
      (fun s h => hs s (by simp [ExprAt.sites, h])) (fun h hm => hh h (by simp [ExprAt.handles, hm])) (fun x hx => hR x (by simp [ExprAt.sends, hx])) (fun w hw => hg w (by simp [ExprAt.globals, hw]))) fun _ hr => hr
  | _, _, .case e cs _, σ, hσ, ht, hs, hh, hR, hg => by
    simp only [encode]
    refine sound_bind (encode_sound hC e σ hσ (fun u hu => ht u (by simp [ExprAt.tys, hu]))
      (fun s h => hs s (by simp [ExprAt.sites, h])) (fun h hm => hh h (by simp [ExprAt.handles, hm])) (fun x hx => hR x (by simp [ExprAt.sends, hx])) (fun w hw => hg w (by simp [ExprAt.globals, hw])))
      fun ⟨x, c⟩ hx => ?_
    have hcs := encodeClauses_sound hC cs σ hσ _ (codeOk_share _ _ hx) (fun u hu => ht u (by simp [ExprAt.tys, hu]))
      (fun s h => hs s (by simp [ExprAt.sites, h])) (fun h hm => hh h (by simp [ExprAt.handles, hm])) (fun x hx => hR x (by simp [ExprAt.sends, hx])) (fun w hw => hg w (by simp [ExprAt.globals, hw]))
    rw [encodeClauses_case (cs := cs) (h := rfl)] at hcs
    exact sound_bind (sound_of_some hcs) fun ⟨_, _⟩ hr => hr
  | _, _, .list items, σ, hσ, ht, hs, hh, hR, hg => by
    simp only [encode]
    refine sound_bind (encodeItems_sound hC items σ hσ (fun u hu => ht u (by simp [ExprAt.tys, hu]))
      (fun s h => hs s (by simpa [ExprAt.sites] using h)) (fun h hm => hh h (by simpa [ExprAt.handles] using hm)) (fun x hx => hR x (by simpa [ExprAt.sends] using hx)) (fun w hw => hg w (by simpa [ExprAt.globals] using hw)))
      fun ⟨ss, c⟩ _ => sound_bind (sound_mapM ss fun _ _ => sound_mono sound_sortedE fun _ _ => trivial) fun _ _ => ?_
    exact sound_bind (listOf_sound hC.sorted _ (ht _ (by simp [ExprAt.tys]))) fun _ _ => ht _ (by simp [ExprAt.tys])
  | _, _, .tuple es, σ, hσ, ht, hs, hh, hR, hg => by
    simp only [encode]
    refine sound_bind (encodes_sound hC es σ hσ (fun u hu => ht u (by simp [ExprAt.tys, hu]))
      (fun s h => hs s (by simpa [ExprAt.sites] using h)) (fun h hm => hh h (by simpa [ExprAt.handles] using hm)) (fun x hx => hR x (by simpa [ExprAt.sends] using hx)) (fun w hw => hg w (by simpa [ExprAt.globals] using hw)))
      fun _ _ => sound_bind sound_need_unencodable fun _ _ => ?_
    exact sound_bind (foundOf_sound hC.sorted (ht _ (by simp [ExprAt.tys])) fun h => h.2) fun _ _ =>
      ht _ (by simp [ExprAt.tys])
  | _, _, .bin op l r, σ, hσ, ht, hs, hh, hR, hg => by
    simp only [encode]
    refine sound_bind (encode_sound hC l σ hσ (fun u hu => ht u (by simp [ExprAt.tys, hu]))
      (fun s h => hs s (by simp [ExprAt.sites, h])) (fun h hm => hh h (by simp [ExprAt.handles, hm])) (fun x hx => hR x (by simp [ExprAt.sends, hx])) (fun w hw => hg w (by simp [ExprAt.globals, hw])))
      fun ⟨x, _⟩ hx => sound_bind (encode_sound hC r σ hσ (fun u hu => ht u (by simp [ExprAt.tys, hu]))
        (fun s h => hs s (by simp [ExprAt.sites, h])) (fun h hm => hh h (by simp [ExprAt.handles, hm])) (fun x hx => hR x (by simp [ExprAt.sends, hx])) (fun w hw => hg w (by simp [ExprAt.globals, hw])))
      fun ⟨y, _⟩ _ => ?_
    exact sound_bind (encodeBin_sound hC.sorted op x y hx (ht _ (by simp [ExprAt.tys]))) fun _ hr => hr
  | _, _, .not e, σ, hσ, ht, hs, hh, hR, hg => by
    simp only [encode]
    exact sound_bind (encode_sound hC e σ hσ (fun u hu => ht u (by simp [ExprAt.tys, hu]))
      (fun s h => hs s (by simpa [ExprAt.sites] using h)) (fun h hm => hh h (by simpa [ExprAt.handles] using hm)) (fun x hx => hR x (by simpa [ExprAt.sends] using hx)) (fun w hw => hg w (by simpa [ExprAt.globals] using hw)))
      fun _ _ => avail_bool
  | _, _, .neg e, σ, hσ, ht, hs, hh, hR, hg => by
    simp only [encode]
    exact sound_bind (encode_sound hC e σ hσ (fun u hu => ht u (by simp [ExprAt.tys, hu]))
      (fun s h => hs s (by simpa [ExprAt.sites] using h)) (fun h hm => hh h (by simpa [ExprAt.handles] using hm)) (fun x hx => hR x (by simpa [ExprAt.sends] using hx)) (fun w hw => hg w (by simpa [ExprAt.globals] using hw)))
      fun _ _ => avail_int
  | _, _, .prim p args hp, _, _, _, _, hh, hR, hg => by
    simp only [encode]
    have hany : p.sends = true → (⟨none, none⟩ : SendSite).Covered L P H := fun hp' =>
      hR _ (by simp [ExprAt.sends, hp'])
    have hnone : handleOf p args none = none := by
      cases hx : handleOf p args none with
      | none => rfl
      | some x =>
        have := (hh x (by simp [ExprAt.handles, hx])).2.1
        simp [handleOf_name hx] at this
    exact sound_bind (primCode_sound hC p args hp hnone hany) fun _ hc => hc
  | _, _, @ExprAt.close _ _ _ Γ' t' site env hΓ' hF ht' body, σ, hσ, ht, hs, hh, hR, hg => by
    simp only [encode]
    refine sound_bind (encodes_sound hC env σ hσ (fun u hu => ht u (by simp [ExprAt.tys, hu]))
      (fun s h => hs s (by simp [ExprAt.sites, h])) (fun h hm => hh h (by simp [ExprAt.handles, hm])) (fun x hx => hR x (by simp [ExprAt.sends, hx])) (fun w hw => hg w (by simp [ExprAt.globals, hw])))
      fun _ _ => sound_bind sound_need_unencodable fun _ _ => ?_
    exact ⟨⟨_, ⟨⟨site, G, D, hΓ', hF, body⟩, ht'⟩⟩, mem_sitesOf.2 (hs _ (by simp [ExprAt.sites])), rfl, rfl⟩
  | _, _, .closeEffect .., _, _, _, _, _, _, _ => rfl
theorem encodes_sound (hC : Covers L P ds) : {Γ : List Ty} → {ts : List Ty} → (es : Exprs G Γ ts) → (σ : Codes L Γ) →
    CodesOk L P ds H Γ σ → (∀ u ∈ ExprsAt.tys es, Avail L u) → (∀ s ∈ ExprsAt.sites D es, s ∈ P) →
    (∀ h ∈ es.handles, HandleOk ds H h) → (∀ x ∈ ExprsAt.sends D es, x.Covered L P H) →
    GlobsOk L P ds H D gs es.globals → Sound (fun p => CodesOk L P ds H ts p.1) (encodes L gs es σ)
  | _, _, .nil, _, _, _, _, _, _, _ => trivial
  | _, _, .cons e es, σ, hσ, ht, hs, hh, hR, hg => by
    simp only [encodes]
    exact sound_bind (encode_sound hC e σ hσ (fun u hu => ht u (by simp [ExprsAt.tys, hu]))
      (fun s h => hs s (by simp [ExprsAt.sites, h])) (fun h hm => hh h (by simp [ExprsAt.handles, hm])) (fun x hx => hR x (by simp [ExprsAt.sends, hx])) (fun w hw => hg w (by simp [ExprsAt.globals, hw])))
      fun _ h1 => sound_bind (encodes_sound hC es σ hσ (fun u hu => ht u (by simp [ExprsAt.tys, hu]))
        (fun s h => hs s (by simp [ExprsAt.sites, h])) (fun h hm => hh h (by simp [ExprsAt.handles, hm])) (fun x hx => hR x (by simp [ExprsAt.sends, hx])) (fun w hw => hg w (by simp [ExprsAt.globals, hw])))
      fun _ h2 => ⟨h1, h2⟩
theorem encodeItems_sound (hC : Covers L P ds) : {Γ : List Ty} → {t : Ty} → (es : Items G Γ t) → (σ : Codes L Γ) →
    CodesOk L P ds H Γ σ → (∀ u ∈ ItemsAt.tys es, Avail L u) → (∀ s ∈ ItemsAt.sites D es, s ∈ P) →
    (∀ h ∈ es.handles, HandleOk ds H h) → (∀ x ∈ ItemsAt.sends D es, x.Covered L P H) →
    GlobsOk L P ds H D gs es.globals → Sound (fun _ => True) (encodeItems L gs es σ)
  | _, _, .nil, _, _, _, _, _, _, _ => trivial
  | _, _, .cons e es, σ, hσ, ht, hs, hh, hR, hg => by
    simp only [encodeItems]
    exact sound_bind (encode_sound hC e σ hσ (fun u hu => ht u (by simp [ItemsAt.tys, hu]))
      (fun s h => hs s (by simp [ItemsAt.sites, h])) (fun h hm => hh h (by simp [ItemsAt.handles, hm])) (fun x hx => hR x (by simp [ItemsAt.sends, hx])) (fun w hw => hg w (by simp [ItemsAt.globals, hw])))
      fun _ _ => sound_bind (encodeItems_sound hC es σ hσ (fun u hu => ht u (by simp [ItemsAt.tys, hu]))
        (fun s h => hs s (by simp [ItemsAt.sites, h])) (fun h hm => hh h (by simp [ItemsAt.handles, hm])) (fun x hx => hR x (by simp [ItemsAt.sends, hx])) (fun w hw => hg w (by simp [ItemsAt.globals, hw])))
      fun _ _ => trivial
theorem encodePatch_sound (hC : Covers L P ds) : {Γ : List Ty} → {ts : List Ty} → (p : Patch G Γ ts) → (σ : Codes L Γ) →
    CodesOk L P ds H Γ σ → (∀ u ∈ PatchAt.tys p, Avail L u) → (∀ s ∈ PatchAt.sites D p, s ∈ P) →
    (∀ h ∈ p.handles, HandleOk ds H h) → (∀ x ∈ PatchAt.sends D p, x.Covered L P H) →
    GlobsOk L P ds H D gs p.globals → (keep : Nat → Term) → (j : Nat) →
    Sound (fun _ => True) (encodePatch L gs p σ keep j)
  | _, _, .nil, _, _, _, _, _, _, _, _, _ => trivial
  | _, _, .keep rest, σ, hσ, ht, hs, hh, hR, hg, keep, j => by
    simp only [encodePatch]
    exact sound_bind (encodePatch_sound hC rest σ hσ (fun u hu => ht u (by simpa [PatchAt.tys] using hu))
      (fun s h => hs s (by simpa [PatchAt.sites] using h)) (fun h hm => hh h (by simpa [PatchAt.handles] using hm)) (fun x hx => hR x (by simpa [PatchAt.sends] using hx)) (fun w hw => hg w (by simpa [PatchAt.globals] using hw)) keep _)
      fun _ _ => trivial
  | _, _, .set e rest, σ, hσ, ht, hs, hh, hR, hg, keep, j => by
    simp only [encodePatch]
    exact sound_bind (encode_sound hC e σ hσ (fun u hu => ht u (by simp [PatchAt.tys, hu]))
      (fun s h => hs s (by simp [PatchAt.sites, h])) (fun h hm => hh h (by simp [PatchAt.handles, hm])) (fun x hx => hR x (by simp [PatchAt.sends, hx])) (fun w hw => hg w (by simp [PatchAt.globals, hw])))
      fun _ _ => sound_bind sound_termE fun _ _ =>
        sound_bind (encodePatch_sound hC rest σ hσ (fun u hu => ht u (by simp [PatchAt.tys, hu]))
          (fun s h => hs s (by simp [PatchAt.sites, h])) (fun h hm => hh h (by simp [PatchAt.handles, hm])) (fun x hx => hR x (by simp [PatchAt.sends, hx])) (fun w hw => hg w (by simp [PatchAt.globals, hw])) keep _)
        fun _ _ => trivial
theorem encodeClauses_sound (hC : Covers L P ds) : {Γ : List Ty} → {t r : Ty} → {sh : List Shape} → {ne : Bool} → (cs : Clauses G Γ t r sh ne) →
    (σ : Codes L Γ) → CodesOk L P ds H Γ σ → (s : Code L t) → CodeOk L P ds H t s → (∀ u ∈ ClausesAt.tys cs, Avail L u) →
    (∀ x ∈ ClausesAt.sites D cs, x ∈ P) → (∀ h ∈ cs.handles, HandleOk ds H h) →
    (∀ x ∈ ClausesAt.sends D cs, x.Covered L P H) → GlobsOk L P ds H D gs cs.globals →
    Sound (fun o => ∀ p, o = some p → CodeOk L P ds H r p.1) (encodeClauses L gs cs σ s)
  | _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, _ => fun _ h => nomatch h
  | _, _, _, _, _, .cons p body rest, σ, hσ, s, hs0, ht, hs, hh, hR, hg => by
    simp only [encodeClauses]
    refine sound_bind (encodePat_sound hC.sorted p s hs0) fun ⟨m, δ⟩ hδ => ?_
    refine sound_bind (encode_sound hC body _ (codesOk_append _ σ hδ hσ) (fun u hu => ht u (by simp [ClausesAt.tys, hu]))
      (fun x h => hs x (by simp [ClausesAt.sites, h])) (fun h hm => hh h (by simp [ClausesAt.handles, hm])) (fun x hx => hR x (by simp [ClausesAt.sends, hx])) (fun w hw => hg w (by simp [ClausesAt.globals, hw])))
      fun ⟨vb, cb⟩ hb => ?_
    refine sound_bind (encodeClauses_sound hC rest σ hσ s hs0 (fun u hu => ht u (by simp [ClausesAt.tys, hu]))
      (fun x h => hs x (by simp [ClausesAt.sites, h])) (fun h hm => hh h (by simp [ClausesAt.handles, hm])) (fun x hx => hR x (by simp [ClausesAt.sends, hx])) (fun w hw => hg w (by simp [ClausesAt.globals, hw])))
      fun o _ => ?_
    cases o with
    | none => intro p hp; cases hp; exact hb
    | some q =>
      exact sound_bind sound_need_unencodable fun c hc => fun p hp => by cases hp; exact codeOk_ite hc hb
  | _, _, _, _, _, .guarded p g body rest, σ, hσ, s, hs0, ht, hs, hh, hR, hg => by
    simp only [encodeClauses]
    refine sound_bind (encodePat_sound hC.sorted p s hs0) fun ⟨m, δ⟩ hδ => ?_
    refine sound_bind (encode_sound hC g _ (codesOk_append _ σ hδ hσ) (fun u hu => ht u (by simp [ClausesAt.tys, hu]))
      (fun x h => hs x (by simp [ClausesAt.sites, h])) (fun h hm => hh h (by simp [ClausesAt.handles, hm])) (fun x hx => hR x (by simp [ClausesAt.sends, hx])) (fun w hw => hg w (by simp [ClausesAt.globals, hw])))
      fun _ _ => ?_
    refine sound_bind (encode_sound hC body _ (codesOk_append _ σ hδ hσ) (fun u hu => ht u (by simp [ClausesAt.tys, hu]))
      (fun x h => hs x (by simp [ClausesAt.sites, h])) (fun h hm => hh h (by simp [ClausesAt.handles, hm])) (fun x hx => hR x (by simp [ClausesAt.sends, hx])) (fun w hw => hg w (by simp [ClausesAt.globals, hw])))
      fun ⟨vb, cb⟩ hb => ?_
    refine sound_bind (encodeClauses_sound hC rest σ hσ s hs0 (fun u hu => ht u (by simp [ClausesAt.tys, hu]))
      (fun x h => hs x (by simp [ClausesAt.sites, h])) (fun h hm => hh h (by simp [ClausesAt.handles, hm])) (fun x hx => hR x (by simp [ClausesAt.sends, hx])) (fun w hw => hg w (by simp [ClausesAt.globals, hw])))
      fun o _ => ?_
    cases o with
    | none => intro p hp; cases hp; exact hb
    | some q =>
      exact sound_bind sound_need_unencodable fun c hc => fun p hp => by cases hp; exact codeOk_ite hc hb
end

end

section
variable {L : Layout} {P : List AnySite} {ds : List (String × ExternalDeclaredV)} {H : List HandleSite}

/-- The global at `v` has a code with no gap behind it, in a layout that covers the node types, kept functions,
handles and sends it and the globals it reads write: those types are available, those kept functions are sites of
`P`, those handles ones check accepted and those sends covered. -/
theorem Defs.encode_sound (hC : Covers L P ds) : {G : List Ty} → (defs : Defs G) → {t : Ty} → {K : List HandleSite} →
    (v : Var G t) → (∀ u ∈ defs.usesAt tysC v.idx, Avail L u) → (∀ s ∈ defs.usesAt sitesC v.idx, s ∈ P) →
    (∀ h ∈ defs.usesAt handlesC v.idx, HandleOk ds K h) → (∀ x ∈ defs.usesAt sendsC v.idx, x.Covered L P K) →
    Sound (fun p => CodeOk L P ds K t p.1) (v.enc (defs.encode L))
  | _ :: _, .snoc defs u0 body, _, _, .here, ht, hs, hh, hw => by
    simp only [Defs.usesAt, Defs.uses, Var.idx, List.getD_cons_zero, ExprAt.usesWith, tysC, sitesC, handlesC, sendsC]
      at ht hs hh hw
    rw [show Var.here.enc (Defs.encode L (defs.snoc u0 body)) = (if u0.outsideSteps = true then
        .error (.unencodable (.unsortable u0)) else Smt.encode L (defs.encode L) body ()) from rfl]
    split
    · rfl
    rename_i hm
    exact Tazuna.Smt.encode_sound defs (defs.encode L) hC body () trivial
      (fun u hu => ht u (List.mem_append_left _ hu))
      (fun s h => hs s (List.mem_append_left _ h)) (fun h hm => hh h (List.mem_append_left _ hm))
      (fun x hx => hw x (List.mem_append_left _ hx))
      (fun w hi => ⟨fun h hm => hh h (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, hm⟩)),
        fun x hx => hw x (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, hx⟩)),
        fun _ hsub hin => Defs.encode_sound hC defs w
          (fun u h => ht u (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, h⟩)))
          (fun s h => hs s (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, h⟩)))
          (fun h hm => ⟨hin h hm, (hh h (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, hm⟩))).2⟩)
          (fun x hx => SendSite.Covered.mono (hw x (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, hx⟩))) (fun _ h => h) hsub)⟩)
  | _ :: _, .snoc defs _ _, _, _, .there v, ht, hs, hh, hw => by
    simp only [Defs.usesAt, Defs.uses, Var.idx, List.getD_cons_succ] at ht hs hh hw
    exact Defs.encode_sound hC defs v ht hs hh hw

/-- The node types, kept functions and handles an expression and the globals it reads write are available, sites of
`P` and handles check accepted. -/
def UsesOk (L : Layout) (P : List AnySite) (ds : List (String × ExternalDeclaredV)) (H : List HandleSite) {G Γ : List Ty}
    {t : Ty} (D : Defs G) (e : Expr G Γ t) : Prop :=
  (∀ u ∈ e.uses tysC D, Avail L u) ∧ (∀ x ∈ e.uses sitesC D, x ∈ P) ∧ (∀ h ∈ e.uses handlesC D, HandleOk ds H h)

theorem globs_of_uses (hC : Covers L P ds) {G Γ : List Ty} {t : Ty} {D : Defs G} {e : Expr G Γ t}
    (hu : UsesOk L P ds H D e) (hw : ∀ x ∈ e.uses sendsC D, x.Covered L P H) :
    GlobsOk L P ds H D (D.encode L) e.globals :=
  fun w hi => ⟨fun h hm => hu.2.2 h (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, hm⟩)),
    fun x hx => hw x (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, hx⟩)),
    fun _ hsub hin => Defs.encode_sound hC D w
      (fun u h => hu.1 u (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, h⟩)))
      (fun s h => hu.2.1 s (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, h⟩)))
      (fun h hm => ⟨hin h hm, (hu.2.2 h (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, hm⟩))).2⟩)
      (fun x hx => SendSite.Covered.mono (hw x (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hi, hx⟩))) (fun _ h => h) hsub)⟩

end

end Tazuna.Smt
