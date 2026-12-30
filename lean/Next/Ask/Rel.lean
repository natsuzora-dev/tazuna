import Next.Ask.Den
import Next.Ask.Sound

/-! **When a shape stands for a value.** `Rel` is what `eval_sound` is stated with: under a reading,
at a place, this shape is this value. It is read at every place further in, so a shape made at one
place stands for the same value wherever it is used (`Rel.mono`). -/

namespace Tazuna.Ask

open Tazuna.Core Tazuna.Smt

/-- What it is for the items of a list, a table or a bag to stand for values. -/
abbrev Reads (a : Ty) : Type := World → Val → Shape a → Prop

section Pieces

variable (I : Interp) {a v : Ty} (R : Reads a)

/-- Item by item. -/
def RelItems (w : World) : List Val → Items a → Prop
  | [], .nil => True
  | x :: xs, .cons y ys => R w x y ∧ RelItems w xs ys
  | [], .cons .. | _ :: _, .nil => False

/-- The length is the list's, and the shape at each index is the item there. -/
def RelSeq (w : World) (xs : List Val) (len : Exp) (at_ : Nat → Exp → Shape a) : Prop :=
  Den I w len (.num xs.length) ∧
  ∀ w' x (i : Nat) u, w ≤ w' → xs[i]? = some u → Den I w' x (.num i) → R w' u (at_ w'.d x)

/-- For every expression, whatever it is worth: either a row holds a key worth the same, and then the
key is there and its value is the row's, or no row does and the key is not there. -/
def RelTable (R : Reads v) (k : Ty) (w : World) (rows : List (Val × Val)) (has : Nat → Exp → Exp)
    (at_ : Nat → Exp → Shape v) : Prop :=
  ∀ w' x sv, w ≤ w' → Den I w' x sv →
    (∃ e, e ∈ rows ∧ toSVal k e.1 = sv ∧ Den I w' (has w'.d x) (.tf true) ∧
      R w' e.2 (at_ w'.d x)) ∨
    ((∀ e, e ∈ rows → toSVal k e.1 ≠ sv) ∧ Den I w' (has w'.d x) (.tf false))

/-- One part of a bag gives these items. For a part over a source they are listed with the value of
the source each is at: the values the condition holds for, each once. -/
def RelPart (w : World) (xs : List Val) : Part a → Prop
  | .one c x => (∃ u, xs = [u] ∧ Den I w c (.tf true) ∧ R w u x) ∨ (xs = [] ∧ Den I w c (.tf false))
  | .over s _ c x => ∃ us : List (SVal × Val), xs = us.map (·.2) ∧ (us.map (·.1)).Nodup ∧
      (∀ u, u ∈ us → SVal.Has I.sig u.1 s) ∧
      ∀ w' y sv, w ≤ w' → SVal.Has I.sig sv s → Den I w' y sv →
        (∃ u, u ∈ us ∧ u.1 = sv ∧ Den I w' (c w'.d y) (.tf true) ∧ R w' u.2 (x w'.d y)) ∨
        ((∀ u, u ∈ us → u.1 ≠ sv) ∧ Den I w' (c w'.d y) (.tf false))

/-- The items are those of the parts, in any order. -/
def RelParts (w : World) : List Val → Parts a → Prop
  | xs, .nil => xs = []
  | xs, .cons p ps => ∃ ys zs, xs.Perm (ys ++ zs) ∧ RelPart I R w ys p ∧ RelParts w zs ps

/-- Of the two sides of an `either`, the one its condition picks. -/
def Either (w : World) (c : Exp) (p q : Prop) : Prop :=
  (Den I w c (.tf true) ∧ p) ∨ (Den I w c (.tf false) ∧ q)

def RelList (w : World) (xs : List Val) : Shape (.list a) → Prop :=
  onList (Either I w) (RelItems R w xs) (RelSeq I R w xs)

end Pieces

/-- No constructor among these is the value's. -/
def NoEntry (I : Interp) (w : World) : {cs : Ctors} → Entries cs → Prop
  | _, .nil => True
  | _, .absent es => NoEntry I w es
  | _, .present c _ es => Den I w c (.tf false) ∧ NoEntry I w es

mutual

/-- **Under this reading, at this place, the shape stands for the value.** -/
def Rel (I : Interp) : (t : Ty) → World → Val → Shape t → Prop
  | .atom a, w, v, s => Den I w s.toExp (toSVal (.atom a) v)
  | .data dn cs, w, v, .opaque _ e => Den I w e (toSVal (.data dn cs) v)
  | .data _ cs, w, v, .data es => ∃ k xs, v = .con k xs ∧ RelEntries I cs w k xs es
  | .list a, w, v, s => ∃ xs, v = .lst xs ∧ RelList I (Rel I a) w xs s
  | .table k v, w, u, s => ∃ rows, u = .tbl rows ∧ onTable (RelTable I (Rel I v) k w rows) s
  | .bag a, w, v, s => ∃ xs, v = .bag xs ∧ onBag (RelParts I (Rel I a) w xs) s

/-- The entry of constructor `k` holds with these fields, and no other does. -/
def RelEntries (I : Interp) : (cs : Ctors) → World → Nat → List Val → Entries cs → Prop
  | .nil, _, _, _, _ => False
  | .cons _ fs _, w, 0, xs, .present c args es =>
      Den I w c (.tf true) ∧ RelFields I fs w xs args ∧ NoEntry I w es
  | .cons _ _ _, _, 0, _, .absent _ => False
  | .cons _ _ r, w, k + 1, xs, .present c _ es => Den I w c (.tf false) ∧ RelEntries I r w k xs es
  | .cons _ _ r, w, k + 1, xs, .absent es => RelEntries I r w k xs es

def RelFields (I : Interp) : (fs : Fields) → World → List Val → FieldShapes fs → Prop
  | .nil, _, xs, _ => xs = []
  | .cons _ t r, w, x :: xs, .cons y ys => Rel I t w x y ∧ RelFields I r w xs ys
  | .cons _ _ _, _, [], _ => False

end

/-! ## Further in, a shape stands for the same value -/

variable {I : Interp} {w w' : World}

/-- What stands for a value here does so further in. -/
def Mono {a : Ty} (R : Reads a) : Prop := ∀ w w' v s, w ≤ w' → R w v s → R w' v s

theorem RelItems.mono {a : Ty} {R : Reads a} (hR : Mono R) (hw : w ≤ w') :
    ∀ {xs : List Val} {ys : Items a}, RelItems R w xs ys → RelItems R w' xs ys
  | [], .nil, h => h
  | _ :: _, .cons _ _, h => ⟨hR _ _ _ _ hw h.1, RelItems.mono hR hw h.2⟩
  | [], .cons .., h | _ :: _, .nil, h => h.elim

theorem RelSeq.mono {a : Ty} {R : Reads a} (hw : w ≤ w') {xs : List Val} {len : Exp}
    {at_ : Nat → Exp → Shape a} (h : RelSeq I R w xs len at_) : RelSeq I R w' xs len at_ :=
  ⟨h.1.mono hw, fun w'' x i u g => h.2 w'' x i u (World.le_trans hw g)⟩

theorem Either.mono {c : Exp} {p q p' q' : Prop} (hw : w ≤ w') (hp : p → p') (hq : q → q')
    (h : Either I w c p q) : Either I w' c p' q' :=
  h.imp (fun h => ⟨h.1.mono hw, hp h.2⟩) (fun h => ⟨h.1.mono hw, hq h.2⟩)

theorem relList_list {a : Ty} {R : Reads a} {xs : List Val} {ys : Items a} :
    RelList I R w xs (.list ys) = RelItems R w xs ys := by
  simp only [RelList, onList]

theorem relList_seq {a : Ty} {R : Reads a} {xs : List Val} {len : Exp}
    {at_ : Nat → Exp → Shape a} : RelList I R w xs (.seq len at_) = RelSeq I R w xs len at_ := by
  simp only [RelList, onList]

theorem relList_either {a : Ty} {R : Reads a} {xs : List Val} {c : Exp} {x y : Shape (.list a)} :
    RelList I R w xs (.either c x y) = Either I w c (RelList I R w xs x) (RelList I R w xs y) := by
  simp only [RelList, onList]

theorem RelList.mono {a : Ty} {R : Reads a} (hR : Mono R) (hw : w ≤ w') {xs : List Val} :
    ∀ {s : Shape (.list a)}, RelList I R w xs s → RelList I R w' xs s
  | .list _, h => by rw [relList_list] at h ⊢; exact h.mono hR hw
  | .seq .., h => by rw [relList_seq] at h ⊢; exact h.mono hw
  | .either x _ y, h => by
      rw [relList_either] at h ⊢
      exact h.mono hw (RelList.mono hR hw) (RelList.mono hR hw)
  | .opaque h _, _ => absurd h (simple_list a)

theorem RelTable.mono {v : Ty} {R : Reads v} (hw : w ≤ w') {k : Ty} {rows : List (Val × Val)}
    {has : Nat → Exp → Exp} {at_ : Nat → Exp → Shape v} (h : RelTable I R k w rows has at_) :
    RelTable I R k w' rows has at_ :=
  fun w'' x sv g => h w'' x sv (World.le_trans hw g)

theorem RelPart.mono {a : Ty} {R : Reads a} (hR : Mono R) (hw : w ≤ w') {xs : List Val} :
    ∀ {p : Part a}, RelPart I R w xs p → RelPart I R w' xs p
  | .one _ _, h => h.imp (fun ⟨u, hx, hc, hu⟩ => ⟨u, hx, hc.mono hw, hR _ _ _ _ hw hu⟩)
      (fun h => ⟨h.1, h.2.mono hw⟩)
  | .over .., h => by
      obtain ⟨us, hx, hn, hs, h⟩ := h
      exact ⟨us, hx, hn, hs, fun w'' y sv g => h w'' y sv (World.le_trans hw g)⟩

theorem RelParts.mono {a : Ty} {R : Reads a} (hR : Mono R) (hw : w ≤ w') :
    ∀ {xs : List Val} {ps : Parts a}, RelParts I R w xs ps → RelParts I R w' xs ps
  | _, .nil, h => h
  | _, .cons _ _, h => by
      obtain ⟨ys, zs, hp, h, hs⟩ := h
      exact ⟨ys, zs, hp, h.mono hR hw, hs.mono hR hw⟩

theorem NoEntry.mono (hw : w ≤ w') : ∀ {cs : Ctors} {es : Entries cs}, NoEntry I w es →
    NoEntry I w' es
  | _, .nil, h => h
  | _, .absent es, h => NoEntry.mono (es := es) hw h
  | _, .present _ _ es, h => ⟨h.1.mono hw, NoEntry.mono (es := es) hw h.2⟩

mutual

theorem Rel.mono' : ∀ {t : Ty}, Mono (Rel I t)
  | .atom _, _, _, _, _, hw, h => Den.mono h hw
  | .data _ _, _, _, _, s, hw, h => by
      cases s with
      | «opaque» _ _ => exact Den.mono h hw
      | data _ => obtain ⟨k, xs, hv, h⟩ := h; exact ⟨k, xs, hv, RelEntries.mono hw h⟩
  | .list _, _, _, _, _, hw, ⟨xs, hv, h⟩ => ⟨xs, hv, RelList.mono Rel.mono' hw h⟩
  | .table _ _, _, _, _, s, hw, ⟨rows, hv, h⟩ => ⟨rows, hv, by
      cases s with
      | «opaque» hs _ => exact absurd hs (simple_table _ _)
      | table _ _ => exact RelTable.mono hw h⟩
  | .bag _, _, _, _, s, hw, ⟨xs, hv, h⟩ => ⟨xs, hv, by
      cases s with
      | «opaque» hs _ => exact absurd hs (simple_bag _)
      | bag _ => exact RelParts.mono Rel.mono' hw h⟩

theorem RelEntries.mono {w w' : World} (hw : w ≤ w') : ∀ {cs : Ctors} {k : Nat} {xs : List Val}
    {es : Entries cs}, RelEntries I cs w k xs es → RelEntries I cs w' k xs es
  | .nil, _, _, _, h => h
  | .cons _ _ _, 0, _, .present _ _ _, h =>
      ⟨h.1.mono hw, RelFields.mono hw h.2.1, h.2.2.mono hw⟩
  | .cons _ _ _, 0, _, .absent _, h => h
  | .cons _ _ _, _ + 1, _, .present _ _ _, h => ⟨h.1.mono hw, RelEntries.mono hw h.2⟩
  | .cons _ _ _, _ + 1, _, .absent es, h => RelEntries.mono (es := es) hw h

theorem RelFields.mono {w w' : World} (hw : w ≤ w') : ∀ {fs : Fields} {xs : List Val}
    {ys : FieldShapes fs}, RelFields I fs w xs ys → RelFields I fs w' xs ys
  | .nil, _, _, h => h
  | .cons _ _ _, _ :: _, .cons _ _, h => ⟨Rel.mono' _ _ _ _ hw h.1, RelFields.mono hw h.2⟩
  | .cons _ _ _, [], _, h => h

end

theorem Rel.mono {t : Ty} {v : Val} {s : Shape t} (h : Rel I t w v s) (hw : w ≤ w') :
    Rel I t w' v s := Rel.mono' _ _ _ _ hw h

end Tazuna.Ask
