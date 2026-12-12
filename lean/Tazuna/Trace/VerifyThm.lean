import Tazuna.Trace.Verify

namespace Tazuna.Trace

open Tazuna.Ir Tazuna.Ir.Step

variable (v : ServiceV)

mutual
theorem Wire.freshNames_strs : (w : Wire) → ∀ s ∈ w.freshNames, s ∈ w.strs
  | .arr ws, s, h => Wire.freshNamess_strs ws s h
  | .obj kvs, s, h => by
    simp only [Wire.freshNames, List.mem_append, Option.mem_toList] at h
    rcases h with h | h
    · rw [freshName?_eq.1 h]; simp [Wire.strs, Wire.strsKvs]
    · exact Wire.freshNamesKvs_strs kvs s h
  | .null, _, h | .bool _, _, h | .num _, _, h | .str _, _, h => by simp [Wire.freshNames] at h
theorem Wire.freshNamess_strs : (ws : List Wire) → ∀ s ∈ Wire.freshNamess ws, s ∈ Wire.strss ws
  | [], _, h => by simp [Wire.freshNamess] at h
  | w :: ws, s, h => by
    simp only [Wire.freshNamess, List.mem_append] at h
    simp only [Wire.strss, List.mem_append]
    exact h.imp (Wire.freshNames_strs w s) (Wire.freshNamess_strs ws s)
theorem Wire.freshNamesKvs_strs : (kvs : List (String × Wire)) → ∀ s ∈ Wire.freshNamesKvs kvs, s ∈ Wire.strsKvs kvs
  | [], _, h => by simp [Wire.freshNamesKvs] at h
  | (_, w) :: kvs, s, h => by
    simp only [Wire.freshNamesKvs, List.mem_append] at h
    simp only [Wire.strsKvs, List.mem_append]
    exact h.imp (Wire.freshNames_strs w s) (Wire.freshNamesKvs_strs kvs s)
end

theorem lookup_strs {kvs : List (String × Wire)} {key : String} {w : Wire} (h : kvs.lookup key = some w) :
    ∀ s ∈ w.strs, s ∈ Wire.strsKvs kvs := by
  induction kvs with
  | nil => simp at h
  | cons kv kvs ih =>
    obtain ⟨k, w'⟩ := kv
    intro s hs
    simp only [List.lookup_cons] at h
    split at h
    · cases h; simp [Wire.strsKvs, hs]
    · simp [Wire.strsKvs, ih h s hs]

section
variable {f g : String → Option IdV}

theorem mapM_congr_strs {β : Type} {F G : Wire → Option β} : (ws : List Wire) →
    (∀ w ∈ ws, (∀ s ∈ w.strs, f s = g s) → F w = G w) → (∀ s ∈ Wire.strss ws, f s = g s) → ws.mapM F = ws.mapM G
  | [], _, _ => rfl
  | w :: ws, hF, h => by
    simp only [List.mapM_cons]
    rw [hF w (by simp) fun s hs => h s (by simp [Wire.strss, hs]),
      mapM_congr_strs ws (fun w' hw' => hF w' (by simp [hw'])) fun s hs => h s (by simp [Wire.strss, hs])]

mutual
theorem dec_congr : (t : Ty) → (w : Wire) → (∀ s ∈ w.strs, f s = g s) → dec f t w = dec g t w
  | .int, .num _, _ | .str, .str _, _ | .point _, .num _, _ | .span, .num _, _ => rfl
  | .bool, w, _ => by cases w <;> rfl
  | .list t, .arr ws, h => by
    show ws.mapM (dec f t) = ws.mapM (dec g t)
    exact mapM_congr_strs ws (fun w _ hw => dec_congr t w hw) (by simpa [Wire.strs] using h)
  | .bag t, .arr ws, h => by
    show ws.mapM (dec f t) = ws.mapM (dec g t)
    exact mapM_congr_strs ws (fun w _ hw => dec_congr t w hw) (by simpa [Wire.strs] using h)
  | .tuple ts, .arr ws, h => by
    show decs f ts ws = decs g ts ws; exact decs_congr ts ws (by simpa [Wire.strs] using h)
  | .adt i _ vs, w, h => by
    by_cases hi : i = PreludeTy.nil.index
    · subst hi; rfl
    rw [dec_adt f hi, dec_adt g hi]
    cases hv : variantOf? w with
    | none => rfl
    | some p =>
      obtain ⟨tag, kvs⟩ := p
      obtain rfl := variantOf?_eq hv
      simp only [Wire.strs, Wire.strsKvs, List.append_nil] at h
      simp only [Option.bind_some, decAlts_congr kvs tag vs h]
      rfl
  | .table k v, .arr ws, h => by
    have e : ∀ f' : String → Option IdV, dec f' (.table k v) (.arr ws) = (do
        let pairs ← ws.mapM fun (w : Wire) => match w with
          | .arr [a, b] => do pure (← dec f' k a, ← dec f' v b)
          | _ => none
        if h : KeysUnique (Ty.semWith Dsl.base k).2 pairs then some ⟨pairs, h⟩ else none) := fun _ => rfl
    rw [e f, e g]
    simp only [Wire.strs] at h
    rw [mapM_congr_strs ws (fun w _ hw => ?_) h]
    match w with
    | .arr [a, b] =>
      simp only
      rw [dec_congr k a fun s hs => hw s (by simp [Wire.strs, Wire.strss, hs]),
        dec_congr v b fun s hs => hw s (by simp [Wire.strs, Wire.strss, hs])]
    | .null | .bool _ | .num _ | .str _ | .obj _ | .arr [] | .arr [_] | .arr (_ :: _ :: _ :: _) => rfl
  | .id, .str _, _ => rfl
  | .id, .obj kvs, h => by
    show (freshName? kvs).bind (fun s => freshOf (f s)) = (freshName? kvs).bind (fun s => freshOf (g s))
    cases hk : freshName? kvs with
    | none => rfl
    | some s =>
      rw [freshName?_eq.1 hk] at h
      simp only [Option.bind_some, h s (by simp [Wire.strs, Wire.strsKvs])]
  | .int, .null, _ | .int, .bool _, _ | .int, .str _, _ | .int, .arr _, _ | .int, .obj _, _ => rfl
  | .span, .null, _ | .span, .bool _, _ | .span, .str _, _ | .span, .arr _, _ | .span, .obj _, _ => rfl
  | .str, .null, _ | .str, .bool _, _ | .str, .num _, _ | .str, .arr _, _ | .str, .obj _, _ => rfl
  | .point _, .null, _ | .point _, .bool _, _ | .point _, .str _, _ | .point _, .arr _, _ | .point _, .obj _, _ => rfl
  | .id, .null, _ | .id, .bool _, _ | .id, .num _, _ | .id, .arr _, _ => rfl
  | .list _, .null, _ | .list _, .bool _, _ | .list _, .num _, _ | .list _, .str _, _ | .list _, .obj _, _ => rfl
  | .bag _, .null, _ | .bag _, .bool _, _ | .bag _, .num _, _ | .bag _, .str _, _ | .bag _, .obj _, _ => rfl
  | .tuple _, .null, _ | .tuple _, .bool _, _ | .tuple _, .num _, _ | .tuple _, .str _, _ | .tuple _, .obj _, _ => rfl
  | .table .., .null, _ | .table .., .bool _, _ | .table .., .num _, _ | .table .., .str _, _
  | .table .., .obj _, _ => rfl
  | .fn .., _, _ | .param _, _, _ | .dsl .., _, _ => rfl
theorem decs_congr : (ts : List Ty) → (ws : List Wire) → (∀ s ∈ Wire.strss ws, f s = g s) →
    decs f ts ws = decs g ts ws
  | [], [], _ => rfl
  | t :: ts, w :: ws, h => by
    simp only [decs]
    rw [dec_congr t w fun s hs => h s (by simp [Wire.strss, hs]),
      decs_congr ts ws fun s hs => h s (by simp [Wire.strss, hs])]
  | [], _ :: _, _ | _ :: _, [], _ => rfl
theorem decFields_congr (kvs : List (String × Wire)) (h : ∀ s ∈ Wire.strsKvs kvs, f s = g s) :
    (fs : List (Field Ty)) → (keys : List String) → decFields f kvs fs keys = decFields g kvs fs keys
  | [], [] => rfl
  | ⟨l, f'⟩ :: fs, key :: keys => by
    show ((do pure (← dec f f' (← kvs.lookup key), ← decFields f kvs fs keys)) :
      Option (Ty.semFieldsWith Dsl.base (⟨l, f'⟩ :: fs)).1) = (do pure (← dec g f' (← kvs.lookup key), ← decFields g kvs fs keys))
    cases hk : kvs.lookup key with
    | none => rfl
    | some w =>
      simp only [Option.bind_eq_bind, Option.bind_some, dec_congr f' w (fun s hs => h s (lookup_strs hk s hs)),
        decFields_congr kvs h fs keys]
  | [], _ :: _ | _ :: _, [] => rfl
theorem decAlts_congr (kvs : List (String × Wire)) (tag : String) : (vs : List (Alt Ty)) →
    (∀ s ∈ Wire.strsKvs kvs, f s = g s) → decAlts f kvs tag vs = decAlts g kvs tag vs
  | [], _ => rfl
  | ⟨_, fs⟩ :: vs, h => by
    simp only [decAlts]
    split
    · simp only [decFields_congr kvs h fs]
    · rw [decAlts_congr kvs tag vs h]
end

end

theorem further_eq (x x' : Verdict) : x.further x' = x ∨ x.further x' = x' := by
  unfold Verdict.further; split <;> split <;> simp

theorem find?_congr_mem {α : Type} {p q : α → Bool} : (l : List α) → (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.find?_cons, h a List.mem_cons_self]
    split
    · rfl
    · exact find?_congr_mem l fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem unreadable_congr {b b' : PartialBinding} {t : Ty} {w : Wire} (h : ∀ x ∈ w.strs, b.ids.keyOf x = b'.ids.keyOf x) :
    unreadable b t w = unreadable b' t w := by
  funext what name
  unfold unreadable
  rw [find?_congr_mem (p := fun s => (b.ids.keyOf s).isNone) (q := fun s => (b'.ids.keyOf s).isNone) w.freshNames
    fun s hs => by rw [h s (Wire.freshNames_strs w s hs)]]

theorem readIn_congr (v : ServiceV) {s : State v} {b b' : PartialBinding} {l : Line}
    (hid : ∀ x, Name.id x ∈ l.inNames → b.ids.keyOf x = b'.ids.keyOf x)
    (hw : ∀ to, Name.wire to ∈ l.inNames → b.wires.keyOf to = b'.wires.keyOf to) : readIn v s b l = readIn v s b' l := by
  have dc : ∀ {w : Wire}, (∀ x ∈ w.strs, Name.id x ∈ l.inNames) → ∀ t, dec b.ids.keyOf t w = dec b'.ids.keyOf t w :=
    fun hs t => dec_congr t _ fun x hx => hid x (hs x hx)
  have uc : ∀ {w : Wire}, (∀ x ∈ w.strs, Name.id x ∈ l.inNames) → ∀ t, unreadable b t w = unreadable b' t w :=
    fun hs _ => unreadable_congr fun x hx => hid x (hs x hx)
  cases l with
  | clock n => rfl
  | timer name w =>
    have := dc (w := w) (fun x hx => by simp [Line.inNames, hx])
    have u := uc (w := w) (fun x hx => by simp [Line.inNames, hx])
    simp only [readIn, this, u]
  | request id name c i =>
    have h1 := dc (w := c) (fun x hx => by simp [Line.inNames, hx])
    have h2 := dc (w := i) (fun x hx => by simp [Line.inNames, hx])
    have u1 := uc (w := c) (fun x hx => by simp [Line.inNames, hx])
    have u2 := uc (w := i) (fun x hx => by simp [Line.inNames, hx])
    simp only [readIn, h1, h2, u1, u2]
  | response to res =>
    have hto := hw to (by cases res <;> simp [Line.inNames])
    have hu : ∀ w, (res = .ok w ∨ res = .error w) → ∀ t, unreadable b t w = unreadable b' t w := fun w hr =>
      uc fun x hx => by rcases hr with rfl | rfl <;> simp [Line.inNames, hx]
    have hda : ∀ o rj, decResponse b o rj res = decResponse b' o rj res := by
      intro o rj
      cases res with
      | ok w =>
        have := dc (w := w) (fun x hx => by simp [Line.inNames, hx])
        cases rj
        · exact this o
        · simp only [decResponse, this]
      | error w =>
        have := dc (w := w) (fun x hx => by simp [Line.inNames, hx])
        cases rj <;> simp only [decResponse, this]
    cases res with
    | ok w => simp only [readIn, hto, hda, hu w (.inl rfl)]
    | error w => simp only [readIn, hto, hda, hu w (.inr rfl)]
  | event name w =>
    have := dc (w := w) (fun x hx => by simp [Line.inNames, hx])
    have u := uc (w := w) (fun x hx => by simp [Line.inNames, hx])
    simp only [readIn, this, u]
  | responded | applied | sent => rfl

/-- `tryAll`'s verdict, unless its empty or limit verdict, is one of its tries'. -/
theorem tryAll_of {α : Type} {stop : Option Nat} {n : Nat} {empty x : Verdict} {f : Nat → α → Verdict × Nat}
    (he : x ≠ empty) (ht : ∀ k, x ≠ .tryLimit k) :
    (as : List α) → (fuel : Nat) → (tryAll stop n empty fuel f as).1 = x → ∃ a ∈ as, ∃ fuel', (f fuel' a).1 = x
  | [], _, h => absurd h.symm he
  | a :: as, fuel, h => by
    unfold tryAll at h
    split at h
    · exact absurd h.symm (ht n)
    · dsimp only at h
      split at h
      · exact ⟨a, List.mem_cons_self, _, h⟩
      · match as, h with
        | [], h => exact ⟨a, List.mem_cons_self, _, h⟩
        | a' :: as', h =>
          dsimp only at h
          split at h
          · obtain ⟨a'', ha'', fuel', h'⟩ := tryAll_of he ht (a' :: as') _ h
            exact ⟨a'', List.mem_cons_of_mem _ ha'', fuel', h'⟩
          · rcases further_eq (f (fuel - 1) a).1 (tryAll stop n empty (f (fuel - 1) a).2 f (a' :: as')).1
              with hf | hf <;> rw [hf] at h
            · exact ⟨a, List.mem_cons_self, _, h⟩
            · obtain ⟨a'', ha'', fuel', h'⟩ := tryAll_of he ht (a' :: as') _ h
              exact ⟨a'', List.mem_cons_of_mem _ ha'', fuel', h'⟩

theorem tryAll_complete {α : Type} {stop : Option Nat} {n : Nat} {empty : Verdict} {f : Nat → α → Verdict × Nat} {a : α}
    (ha : ∀ fuel, (f fuel a).1.settled stop = true) : (as : List α) → a ∈ as → (fuel : Nat) →
    (tryAll stop n empty fuel f as).1.settled stop = true
  | [], h, _ => absurd h (by simp)
  | c :: as, h, fuel => by
    unfold tryAll
    split
    · rfl
    · dsimp only
      split
      · assumption
      · rename_i hs
        have hc : c ≠ a := by rintro rfl; exact hs (ha _)
        match as, h with
        | [], h => exact absurd (List.mem_singleton.1 h).symm hc
        | c' :: as', h =>
          dsimp only
          have := tryAll_complete (n := n) (empty := empty) ha (c' :: as') ((List.mem_cons.1 h).resolve_left (Ne.symm hc)) (f (fuel - 1) c).2
          simp [this]

def SpaceCandidates.Agrees {κ : Type} (C : SpaceCandidates κ String) (b : PartialBinding1 κ) (f : κ → String) : Prop :=
  ∀ k s, (k, s) ∈ b ↔ k ∈ C.keys ∧ f k = s

def Agrees (b : PartialBinding) (β : Binding) (C : Candidates) : Prop := C.ids.Agrees b.ids β.ids ∧ C.wires.Agrees b.wires β.wires

theorem find_pair {α : Type} {L : List (α × String)} {x : String} {y : α} (hy : (y, x) ∈ L)
    (hu : ∀ y', (y', x) ∈ L → y' = y) : (L.find? (·.2 == x)).map (·.1) = some y := by
  cases h : L.find? (·.2 == x) with
  | none => exact absurd (List.find?_eq_none.1 h _ hy) (by simp)
  | some p =>
    have hp := List.mem_of_find?_eq_some h
    have h2 : p.2 = x := by simpa using List.find?_some h
    obtain ⟨y', x'⟩ := p
    simp only at h2; subst h2
    simp [hu y' hp]

theorem find_none {α : Type} {L : List (α × String)} {x : String} (hn : ∀ y, (y, x) ∉ L) :
    L.find? (·.2 == x) = none :=
  List.find?_eq_none.2 fun p hp he => hn p.1 (by
    have : p.2 = x := by simpa using he
    rw [← this]; exact hp)

namespace SpaceCandidates

variable {κ : Type} {C : SpaceCandidates κ String} {f : κ → String}

theorem mem_bind {k : κ} {s : String} : (k, s) ∈ C.bind ↔ ([k], [s]) ∈ C.blocks := by
  simp only [bind, List.mem_filterMap]
  constructor
  · rintro ⟨b, hb, h⟩
    match b, h with
    | ([_], [_]), h => cases h; exact hb
  · intro h; exact ⟨_, h, rfl⟩

theorem keyOf_bind (hC : C.Ok) (h : C.Has f) {b : PartialBinding1 κ} (ha : C.Agrees b f) {x : String}
    (hd : x ∈ C.names → ∃ k, ([k], [x]) ∈ C.blocks) : b.keyOf x = C.bind.keyOf x := by
  simp only [PartialBinding1.keyOf]
  by_cases hx : x ∈ C.names
  · obtain ⟨k, hk⟩ := hd hx
    have hkm : k ∈ C.keys := mem_keys hk (by simp)
    have hy : f k = x := by simpa using h _ hk
    rw [find_pair ((ha k x).2 ⟨hkm, hy⟩) fun y' hy' => by
        obtain ⟨h1, h2⟩ := (ha y' x).1 hy'
        exact h.inj hC _ h1 _ hkm (h2.trans hy.symm),
      find_pair (mem_bind.2 hk) fun y' hy' => by
        have := hC.block_unique_name (mem_bind.1 hy') hk (s := x) (by simp) (by simp)
        simpa using this]
  · rw [find_none (L := b) fun y hy => hx (by
        have := (ha y x).1 hy
        exact this.2 ▸ h.mem this.1),
      find_none (L := C.bind) fun y hy => hx (mem_names (mem_bind.1 hy) (by simp))]

end SpaceCandidates

theorem lookup_mem {α γ : Type} [BEq α] [LawfulBEq α] {a : α} {c : γ} : {L : List (α × γ)} → L.lookup a = some c →
    (a, c) ∈ L
  | [], h => by simp at h
  | (a', c') :: L, h => by
    simp only [List.lookup_cons] at h
    split at h
    · rename_i he; cases h; simp [beq_iff_eq.1 he]
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem lookup_isSome {α γ : Type} [BEq α] [LawfulBEq α] {a : α} {c : γ} : {L : List (α × γ)} → (a, c) ∈ L →
    ∃ c', L.lookup a = some c'
  | [], h => absurd h (by simp)
  | (a', c') :: L, h => by
    simp only [List.lookup_cons]
    split
    · exact ⟨_, rfl⟩
    · rename_i he
      rcases List.mem_cons.1 h with e | h
      · cases e; simp at he
      · exact lookup_isSome h

theorem PartialBinding1.OneToOne.name_of_mem {κ : Type} [DecidableEq κ] {b : PartialBinding1 κ} {f : κ → String} (h : b.OneToOne) {k : κ} {s : String}
    (hk : (k, s) ∈ b) : b.over f k = s := by
  obtain ⟨s', hs'⟩ := lookup_isSome hk
  simp only [PartialBinding1.over, hs']
  exact h.keys k s' s (lookup_mem hs') hk

theorem PartialBinding1.OneToOne.keyOf_of_mem {κ : Type} {b : PartialBinding1 κ} (h : b.OneToOne) {k : κ} {s : String}
    (hk : (k, s) ∈ b) : b.keyOf s = some k :=
  find_pair hk fun _ hy => h.names _ k s hy hk

theorem PartialBinding.name_id {b : PartialBinding} {β : Binding} (h : b.OneToOne) {x : IdV} {s : String} (hx : (x, s) ∈ b.ids) :
    b.name β (.id x) = .id s := congrArg Name.id (h.ids.name_of_mem hx)

theorem PartialBinding.name_wire {b : PartialBinding} {β : Binding} (h : b.OneToOne) {n : Nat} {s : String} (hn : (n, s) ∈ b.wires) :
    b.name β (.wire n) = .wire s := congrArg Name.wire (h.wires.name_of_mem hn)

theorem map_inj_of {α γ : Type} {f : α → γ} (hf : ∀ a b, f a = f b → a = b) :
    {l l' : List α} → l.map f = l'.map f → l = l'
  | [], [], _ => rfl
  | a :: l, b :: l', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf a b h.1, map_inj_of hf h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem same_atoms {α : Type} [Leaf α] {H H' : List ErlangTerm} (h : Tree.Same (α := α) (.seq (H.map .atom)) (.seq (H'.map .atom))) :
    H = H' := by
  simp only [Tree.Same, Tree.erl, Tree.erls_eq, List.map_map, ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.list.injEq,
    true_and, and_true] at h
  exact map_inj_of (fun a b e => by simpa [Tree.erl] using e) h

theorem tree_heads {v : ServiceV} {β : Key → Name} {e : Expect v} {l : Line}
    {te : Tree Key} {tl : Tree Name} {ty : Option Ty} (he : e.tree v = some te) (hl : lineTree ty l = some tl)
    (hs : Tree.Same (te.map β) tl) : l.head = some (e.head v) := by
  simp only [Expect.tree, Option.map_eq_some_iff] at he
  obtain ⟨b, -, rfl⟩ := he
  simp only [lineTree, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
  obtain ⟨h, hh, b', -, rfl⟩ := hl
  simp only [Tree.map, Tree.maps_eq, List.map_cons, List.map_nil, Tree.same_seq, Forall2, List.map_map] at hs
  have hmap : ∀ H : List ErlangTerm, (H.map Tree.atom).map (Tree.map β) = H.map Tree.atom := fun H => by
    induction H with
    | nil => rfl
    | cons x H ih => simp only [List.map_cons, ih]; rfl
  have := same_atoms (α := Name) (H := e.head v) (H' := h) (by
    have h1 := hs.1
    rw [Tree.same_seq]
    rwa [← List.map_map, hmap] at h1)
  rw [hh, this]

section
variable {T : List TypeDecl} {v : ServiceV}

theorem Tree.map_atoms {α γ : Type} (f : α → γ) (hs : List ErlangTerm) :
    Tree.map f (.seq (hs.map Tree.atom)) = .seq (hs.map Tree.atom) := by
  simp only [Tree.map, Tree.maps_eq, List.map_map]; rfl

theorem leavess_atoms {α : Type} (hs : List ErlangTerm) : Tree.leavess (hs.map (Tree.atom (α := α))) = [] := by
  induction hs with
  | nil => rfl
  | cons h hs ih => simp [Tree.leavess, Tree.leaves, ih]

theorem keys_of {e : Expect v} {b : List (Tree Key)} (hb : e.body v = some b) :
    Expect.keys v e = Tree.leavess b := by
  simp [Expect.keys, Expect.tree, hb, Tree.leaves, Tree.leavess, leavess_atoms]

theorem treeW_of {β : Key → Name} {e : Expect v} {l : Line} {b : List (Tree Key)} {bl : List (Tree Name)}
    (hb : e.body v = some b) (hh : l.head = some (e.head v)) (hl : l.body (Expect.ty v e) = some bl)
    (hs : Forall2 Tree.Same (b.map (Tree.map β)) bl) : TreeW v β e l := by
  refine ⟨.seq [.seq ((e.head v).map .atom), .seq b], .seq [.seq ((e.head v).map .atom), .seq bl],
    by simp [Expect.tree, hb], by simp [lineTree, hh, hl], ?_⟩
  simp only [Tree.map, Tree.maps_eq, List.map_cons, List.map_nil]
  refine Tree.same_seq.2 ⟨?_, Tree.same_seq.2 hs, trivial⟩
  rw [← Tree.maps_eq, ← Tree.map, Tree.map_atoms]
  rfl

theorem treeW_body {β : Key → Name} {e : Expect v} {l : Line} (h : TreeW v β e l) :
    l.head = some (e.head v) ∧ ∃ b bl, e.body v = some b ∧ l.body (Expect.ty v e) = some bl ∧
      Forall2 Tree.Same (b.map (Tree.map β)) bl := by
  obtain ⟨te, tl, he, hl, hs⟩ := h
  refine ⟨tree_heads he hl hs, ?_⟩
  simp only [Expect.tree, Option.map_eq_some_iff] at he
  obtain ⟨b, hb, rfl⟩ := he
  simp only [lineTree, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
  obtain ⟨hd, -, bl, hbl, rfl⟩ := hl
  simp only [Tree.map, Tree.maps_eq, List.map_cons, List.map_nil, Tree.same_seq, Forall2] at hs
  exact ⟨b, bl, hb, hbl, hs.2.1⟩

theorem PartialBinding1.keyOf_mem {κ : Type} {b : PartialBinding1 κ} {s : String} {k : κ} (h : b.keyOf s = some k) : (k, s) ∈ b := by
  simp only [PartialBinding1.keyOf, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  have h2 : p.2 = s := by simpa using List.find?_some hp
  rw [← h2]; exact List.mem_of_find?_eq_some hp

theorem PartialBinding.undoes {b : PartialBinding} {β : Binding} (hone : b.OneToOne) {ks : List Key} (hk : ∀ k ∈ ks, b.Binds k) :
    Undoes b.ids.keyOf (b.name β) ks := fun i s hi he => by
  obtain ⟨t, ht⟩ := hk _ hi
  rw [PartialBinding.name_id hone ht] at he
  have hts : t = s := by injection he
  subst hts
  exact hone.ids.keyOf_of_mem ht

theorem writes_of_tree {b : PartialBinding} {β : Binding} (hone : b.OneToOne) {t : Ty} (hc : t.comparable = true) {x : t.den0} {w : Wire}
    {te : Tree Key} {tl : Tree Name} (h1 : valTree t x = some te) (h2 : wireTree t w = some tl)
    (h3 : Tree.Same (te.map (b.name β)) tl) (hk : ∀ k ∈ te.leaves, b.Binds k) : b.Writes t x w :=
  tree_dec b.ids.keyOf (b.name β) t hc x w te tl h1 h2 h3 (PartialBinding.undoes hone hk)

theorem tree_of_writes {b : PartialBinding} {β : Binding} (hone : b.OneToOne) {t : Ty} {x : t.den0} {w : Wire} (h : b.Writes t x w) :
    ∃ te tl, valTree t x = some te ∧ wireTree t w = some tl ∧ Tree.Same (te.map (b.name β)) tl := by
  obtain ⟨y, hy, hs⟩ := h
  obtain ⟨te, tl, h1, h2, h3⟩ := dec_tree b.ids.keyOf (b.name β) (fun _ _ h => PartialBinding.name_id hone (PartialBinding1.keyOf_mem h)) t w y hy
  obtain ⟨te', h1', hs'⟩ := valTree_same t y x (Ty.same_symm hs) te h1
  exact ⟨te', tl, h1', h2, (Tree.Same.map (b.name β) hs').symm.trans h3⟩

theorem same_rules {rs rs' : List String} {f : Key → Name} :
    Tree.Same ((Tree.bag (rs.map (Tree.atom ∘ ErlangTerm.bin))).map f) (.bag (rs'.map (Tree.atom ∘ ErlangTerm.bin))) ↔
      rs.Perm rs' := by
  have hm : (Tree.bag (rs.map (Tree.atom ∘ ErlangTerm.bin))).map f = .bag (rs.map (Tree.atom ∘ ErlangTerm.bin)) := by
    simp only [Tree.map, Tree.maps_eq, List.map_map]; rfl
  rw [hm]
  simp only [Tree.Same, Tree.erl, Tree.erls_eq, List.map_map, ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.list.injEq,
    true_and, and_true, ErlangTerm.sort_eq_iff]
  constructor
  · intro h
    obtain ⟨l', hl', he⟩ := perm_map_inv h rfl
    rw [map_inj_of (fun a b e => by simpa [Tree.erl] using e) he]; exact hl'
  · intro h; exact h.map _

theorem lineW_of_treeW {b : PartialBinding} {β : Binding} (hone : b.OneToOne) {e : Expect v} {l : Line}
    (hk : ∀ k ∈ Expect.keys v e, b.Binds k) (hc : ∀ t, Expect.ty v e = some t → t.comparable = true)
    (h : TreeW v (b.name β) e l) : LineW v b e l := by
  obtain ⟨hh, bs, bl, hb, hl, hs⟩ := treeW_body h
  rw [keys_of hb] at hk
  cases e with
  | responded to o =>
    cases l <;> simp [Line.head, Expect.head] at hh
    rename_i to' a
    obtain ⟨rfl, htag⟩ := hh
    refine ⟨rfl, ?_⟩
    rcases o with _ | (_ | _ | _ | _ | _) <;> cases a <;> simp [outcomeTag, responseTag] at htag
    · trivial
    · rename_i x w
      obtain ⟨ty, x⟩ := x
      simp only [Expect.body, Option.map_eq_some_iff] at hb
      obtain ⟨te, hte, rfl⟩ := hb
      simp only [Line.body, Expect.ty, Option.bind_some, Option.map_eq_some_iff] at hl
      obtain ⟨tl, htl, rfl⟩ := hl
      exact writes_of_tree hone (hc ty rfl) hte htl hs.1 (by simpa [Tree.leavess] using hk)
    · rename_i x w
      obtain ⟨ty, x⟩ := x
      simp only [Expect.body, Option.map_eq_some_iff] at hb
      obtain ⟨te, hte, rfl⟩ := hb
      simp only [Line.body, Expect.ty, Option.bind_some, Option.map_eq_some_iff] at hl
      obtain ⟨tl, htl, rfl⟩ := hl
      exact writes_of_tree hone (hc ty rfl) hte htl hs.1 (by simpa [Tree.leavess] using hk)
    · rename_i w
      simp only [Expect.body, Option.some.injEq] at hb
      simp only [Line.body, Option.some.injEq] at hl
      subst hb hl
      cases w with
      | callers => rfl
      | rules rs => simp [Inadmissible.trees, Forall2] at hs
    · rename_i w rs'
      simp only [Expect.body, Option.some.injEq] at hb
      simp only [Line.body, Option.some.injEq] at hl
      subst hb hl
      cases w with
      | callers => simp [Inadmissible.trees, Forall2] at hs
      | rules rs => exact ⟨rs, rfl, same_rules.1 hs.2.1⟩
  | applied ev =>
    cases l <;> simp [Line.head, Expect.head] at hh
    rename_i w
    simp only [Expect.body, Option.map_eq_some_iff] at hb
    obtain ⟨te, hte, rfl⟩ := hb
    simp only [Line.body, Expect.ty, Option.bind_some, Option.map_eq_some_iff] at hl
    obtain ⟨tl, htl, rfl⟩ := hl
    exact writes_of_tree hone (hc _ rfl) hte htl hs.1 (by simpa [Tree.leavess] using hk)
  | sent id x n i =>
    obtain ⟨ty, i⟩ := i
    cases l <;> simp [Line.head, Expect.head] at hh
    rename_i wn x' n' w
    obtain ⟨rfl, rfl⟩ := hh
    simp only [Expect.body, Option.map_eq_some_iff] at hb
    obtain ⟨te, hte, rfl⟩ := hb
    simp only [Line.body, Expect.ty, Option.bind_some, Option.map_eq_some_iff] at hl
    obtain ⟨tl, htl, rfl⟩ := hl
    simp only [List.map_cons, List.map_nil, Forall2, Tree.map] at hs
    obtain ⟨⟨m, hm⟩, -⟩ : b.Binds (.wire id) ∧ True := ⟨hk _ (by simp [Tree.leavess, Tree.leaves]), trivial⟩
    have hw : b.name β (.wire id) = .wire wn := Tree.same_leaf.1 hs.1
    rw [PartialBinding.name_wire hone hm] at hw
    have hmw : m = wn := by injection hw
    subst hmw
    exact ⟨rfl, rfl, hone.wires.keyOf_of_mem hm,
      writes_of_tree hone (hc ty rfl) hte htl hs.2.1 fun k hk' => hk k (by simp [Tree.leavess, Tree.leaves, hk'])⟩

theorem treeW_of_lineW {b : PartialBinding} {β : Binding} (hone : b.OneToOne) {e : Expect v} {l : Line}
    (h : LineW v b e l) : TreeW v (b.name β) e l := by
  cases e with
  | responded to o =>
    cases l <;> simp only [LineW] at h
    rename_i to' a
    obtain ⟨rfl, h⟩ := h
    rcases o with _ | (_ | _ | _ | _ | _) <;> cases a <;> simp only at h
    · exact treeW_of (b := []) rfl rfl rfl trivial
    · rename_i x w
      obtain ⟨ty, x⟩ := x
      obtain ⟨te, tl, h1, h2, h3⟩ := tree_of_writes hone h
      exact treeW_of (b := [te]) (bl := [tl]) (by simp [Expect.body, h1]) rfl (by simp [Line.body, Expect.ty, h2])
        ⟨h3, trivial⟩
    · rename_i x w
      obtain ⟨ty, x⟩ := x
      obtain ⟨te, tl, h1, h2, h3⟩ := tree_of_writes hone h
      exact treeW_of (b := [te]) (bl := [tl]) (by simp [Expect.body, h1]) rfl (by simp [Line.body, Expect.ty, h2])
        ⟨h3, trivial⟩
    · subst h
      exact treeW_of rfl rfl rfl ⟨by simp [Tree.Same, Tree.map, Tree.erl], trivial⟩
    · obtain ⟨rs, rfl, hp⟩ := h
      exact treeW_of rfl rfl rfl ⟨by simp [Tree.Same, Tree.map, Tree.erl], same_rules.2 hp, trivial⟩
  | applied ev =>
    cases l <;> simp only [LineW] at h
    obtain ⟨te, tl, h1, h2, h3⟩ := tree_of_writes hone h
    exact treeW_of (b := [te]) (bl := [tl]) (by simp [Expect.body, h1]) rfl (by simp [Line.body, Expect.ty, h2])
      ⟨h3, trivial⟩
  | sent id x n i =>
    obtain ⟨ty, i⟩ := i
    cases l <;> simp only [LineW] at h
    rename_i wn _ _ _
    obtain ⟨rfl, rfl, hw, h⟩ := h
    obtain ⟨te, tl, h1, h2, h3⟩ := tree_of_writes hone h
    refine treeW_of (b := [.leaf (.wire id), te]) (bl := [.leaf (.wire wn), tl]) (by simp [Expect.body, h1]) rfl
      (by simp [Line.body, Expect.ty, h2]) ⟨?_, h3, trivial⟩
    show Tree.Same (.leaf (b.name β (.wire id))) _
    rw [PartialBinding.name_wire hone (PartialBinding1.keyOf_mem hw)]; rfl

theorem mem_reading {es : List (Expect v)} {ls : List Line} {R : List (Tree Name)}
    (h : reading v es ls = some R) : Forall2 (fun l r => ∃ e ∈ es, l.head = some (e.head v) ∧
      lineTree (Expect.ty v e) l = some r) ls R :=
  forall2_imp (fun l r h => by
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨e, hf, h⟩ := h
    have hp := List.find?_some hf
    simp only [beq_iff_eq] at hp
    exact ⟨e, List.mem_of_find?_eq_some hf, hp.symm, h⟩) (mapM_forall2 h)

theorem expTrees_spec {es : List (Expect v)} {ets : List (Tree Key)} (h : expTrees v es = some ets) :
    Forall2 (fun e t => e.tree v = some t) es ets :=
  mapM_forall2 h

def HeadsTyped (es : List (Expect v)) : Prop :=
  ∀ e ∈ es, ∀ e' ∈ es, e.head v = e'.head v → Expect.ty v e = Expect.ty v e'

theorem reading_sound {β : Key → Name} {es : List (Expect v)} {ls : List Line} {R : List (Tree Name)}
    {ets : List (Tree Key)} (ht : HeadsTyped es) (hR : reading v es ls = some R)
    (he : expTrees v es = some ets) (hm : Multi (fun a b => Tree.Same (a.map β) b) ets R) :
    Multi (TreeW v β) es ls := by
  refine Multi.imp_mem (fun e he' l _ h => ?_) (multi_forall2_comp (forall2_multi_comp (expTrees_spec he) hm)
    (mem_reading hR))
  obtain ⟨r, ⟨te, hte, hs⟩, e', he'', hh, hl⟩ := h
  exact ⟨te, r, hte, ht e he' e' he'' (Option.some.inj ((tree_heads hte hl hs).symm.trans hh)) ▸ hl, hs⟩

theorem reading_complete {β : Key → Name} {es : List (Expect v)} {ls : List Line}
    (ht : HeadsTyped es) (hm : Multi (TreeW v β) es ls) :
    ∃ ets, expTrees v es = some ets ∧ ∃ R, reading v es ls = some R ∧
      Multi (fun a b => Tree.Same (a.map β) b) ets R := by
  obtain ⟨ls', hf, hp⟩ := hm
  have build : ∀ (es' : List (Expect v)) (ls'' : List Line), (∀ e ∈ es', e ∈ es) → Forall2 (TreeW v β) es' ls'' →
      ∃ ets R', Forall2 (fun e t => e.tree v = some t) es' ets ∧
        Forall2 (fun a b => Tree.Same (a.map β) b) ets R' ∧
        Forall2 (fun l r => (do lineTree (Expect.ty v (← es.find? fun e => some (e.head v) == l.head)) l) = some r)
          ls'' R' := by
    intro es' ls''
    induction es' generalizing ls'' with
    | nil => intro _ h; cases ls'' with
      | nil => exact ⟨[], [], trivial, trivial, trivial⟩
      | cons => exact h.elim
    | cons e es' ih =>
      intro hsub h
      cases ls'' with
      | nil => exact h.elim
      | cons l ls'' =>
        obtain ⟨⟨te, tl, hte, htl, hs⟩, hs'⟩ := h
        obtain ⟨ets, R', h1, h2, h3⟩ := ih ls'' (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) hs'
        have hes := hsub e List.mem_cons_self
        have hh := tree_heads hte htl hs
        obtain ⟨e', hf'⟩ := Option.isSome_iff_exists.1
          (List.find?_isSome (p := fun e => some (e.head v) == l.head) |>.2 ⟨e, hes, by simp [hh]⟩)
        have hp := List.find?_some hf'
        simp only [beq_iff_eq] at hp
        have hty := ht _ (List.mem_of_find?_eq_some hf') e hes (Option.some.inj (hp.trans hh))
        exact ⟨te :: ets, tl :: R', ⟨hte, h1⟩, ⟨hs, h2⟩, ⟨by simp [hf', hty, htl], h3⟩⟩
  obtain ⟨ets, R', h1, h2, h3⟩ := build es ls' (fun _ h => h) hf
  obtain ⟨R, hRp, hR⟩ := forall2_perm hp (forall2_flip h3)
  exact ⟨ets, mapM_of_forall2 h1, R, mapM_of_forall2 (forall2_flip hR), R', h2, hRp.symm⟩

end

namespace SpaceCandidates

variable {κ : Type} {C : SpaceCandidates κ String} {f g : κ → String}

theorem Agrees.congr {b : PartialBinding1 κ} (hfg : ∀ k ∈ C.keys, f k = g k) (h : C.Agrees b f) : C.Agrees b g :=
  fun k s => (h k s).trans ⟨fun ⟨h1, h2⟩ => ⟨h1, (hfg k h1).symm.trans h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (hfg k h1).trans h2⟩⟩

theorem Agrees.keys {C' : SpaceCandidates κ String} {b : PartialBinding1 κ} (hk : ∀ k, k ∈ C.keys ↔ k ∈ C'.keys) (h : C.Agrees b f) :
    C'.Agrees b f := fun k s => (h k s).trans (by rw [hk])

theorem Agrees.one (hC : C.Ok) (h : C.Has f) {b : PartialBinding1 κ} (ha : C.Agrees b f) : b.OneToOne :=
  ⟨fun k s s' h1 h2 => ((ha k s).1 h1).2.symm.trans ((ha k s').1 h2).2,
    fun k k' s h1 h2 => h.inj hC _ ((ha k s).1 h1).1 _ ((ha k' s).1 h2).1 (((ha k s).1 h1).2.trans ((ha k' s).1 h2).2.symm)⟩

def bindOf (f : κ → String) (C : SpaceCandidates κ String) : PartialBinding1 κ := C.keys.map fun k => (k, f k)

theorem bindOf_agrees : C.Agrees (bindOf f C) f := fun k s => by
  simp only [bindOf, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨k', hk', rfl, rfl⟩; exact ⟨hk', rfl⟩
  · rintro ⟨hk, rfl⟩; exact ⟨k, hk, rfl, rfl⟩

theorem Agrees.grows {C₀ : SpaceCandidates κ String} {b₀ b : PartialBinding1 κ} {ks : List κ} (hC : C.Ok) (h : C.Has f)
    (ha₀ : C₀.Agrees b₀ f) (ha : C.Agrees b f) (hk : ∀ k, k ∈ C.keys ↔ k ∈ C₀.keys ∨ k ∈ ks) : b₀.Grows ks b :=
  ⟨fun p hp => by obtain ⟨h1, h2⟩ := (ha₀ p.1 p.2).1 hp; exact (ha p.1 p.2).2 ⟨(hk _).2 (.inl h1), h2⟩,
    fun p hp => by
      obtain ⟨h1, h2⟩ := (ha p.1 p.2).1 hp
      exact ((hk _).1 h1).imp (fun h1 => (ha₀ p.1 p.2).2 ⟨h1, h2⟩) id,
    fun k hk' => ⟨_, (ha k _).2 ⟨(hk k).2 (.inr hk'), rfl⟩⟩, ha.one hC h⟩

theorem agrees_self [DecidableEq κ] {b : PartialBinding1 κ} {f : κ → String} (hone : b.OneToOne) (hb : ∀ k ∈ C.keys, b.Binds k)
    (hk : ∀ p ∈ b, p.1 ∈ C.keys) : C.Agrees b (b.over f) := fun k s =>
  ⟨fun hp => ⟨hk _ hp, hone.name_of_mem hp⟩, fun ⟨h1, he⟩ => by
    obtain ⟨t, ht⟩ := hb k h1
    exact (hone.name_of_mem ht).symm.trans he ▸ ht⟩

end SpaceCandidates

namespace Candidates

variable {C : Candidates} {β β' : Binding}

theorem agrees_congr {b : PartialBinding} (hβ : ∀ k ∈ C.keys, β.name k = β'.name k) (h : Agrees b β C) : Agrees b β' C :=
  ⟨h.1.congr fun x hx => by simpa [Binding.name] using hβ (.id x) (by simpa using hx),
    h.2.congr fun n hn => by simpa [Binding.name] using hβ (.wire n) (by simpa using hn)⟩

theorem agrees_keys {C' : Candidates} {b : PartialBinding} (hk : ∀ k, k ∈ C.keys ↔ k ∈ C'.keys) (h : Agrees b β C) :
    Agrees b β C' :=
  ⟨h.1.keys fun x => by simpa using hk (.id x), h.2.keys fun n => by simpa using hk (.wire n)⟩

theorem agrees_one (hC : C.Ok) (h : C.Has β) {b : PartialBinding} (ha : Agrees b β C) : b.OneToOne :=
  ⟨ha.1.one hC.ids h.1, ha.2.one hC.wires h.2⟩

def bindOf (β : Binding) (C : Candidates) : PartialBinding := ⟨SpaceCandidates.bindOf β.ids C.ids, SpaceCandidates.bindOf β.wires C.wires⟩

theorem bindOf_agrees : Agrees (bindOf β C) β C := ⟨SpaceCandidates.bindOf_agrees, SpaceCandidates.bindOf_agrees⟩

end Candidates

section
variable {T : List TypeDecl} {v : ServiceV}

theorem leavess_ets {es : List (Expect v)} {ets : List (Tree Key)} (h : expTrees v es = some ets) :
    Tree.leavess ets = es.flatMap (Expect.keys v) := by
  have hf := expTrees_spec h
  clear h
  induction es generalizing ets with
  | nil => cases ets with
    | nil => rfl
    | cons => exact hf.elim
  | cons e es ih =>
    cases ets with
    | nil => exact hf.elim
    | cons t ets =>
      obtain ⟨hte, hs⟩ := hf
      simp only [Tree.leavess, List.flatMap_cons, Expect.keys, hte, Option.toList_some, List.flatMap_nil, List.append_nil]
      rw [ih hs]

theorem treeW_congr {β β' : Key → Name} {e : Expect v} {l : Line}
    (hβ : ∀ k ∈ Expect.keys v e, β k = β' k) (h : TreeW v β e l) : TreeW v β' e l := by
  obtain ⟨te, tl, hte, htl, hs⟩ := h
  refine ⟨te, tl, hte, htl, ?_⟩
  rw [← Tree.map_congr te fun k hk => hβ k (by simp [Expect.keys, hte, hk])]
  exact hs

theorem stepIn_error [Runnable v] {s : State v} {b : PartialBinding} {n : Nat} {l : Line} {e : Verdict}
    (h : stepIn v s b n l = .error e) : e ≠ .passed := by
  unfold stepIn at h
  split at h
  · cases h; nofun
  · cases h; nofun
  · dsimp only at h
    split at h
    · cases h; nofun
    · cases h; nofun
    · cases h

end

namespace Candidates

variable {C : Candidates} {β : Binding}

theorem name_eq (hC : C.Ok) (h : C.Has β) {b : PartialBinding} (ha : Agrees b β C) {k : Key} (hk : k ∈ C.keys) :
    b.name β k = β.name k := by
  have hone := agrees_one hC h ha
  cases k with
  | id x => exact PartialBinding.name_id hone ((ha.1 x _).2 ⟨by simpa using hk, rfl⟩)
  | wire n => exact PartialBinding.name_wire hone ((ha.2 n _).2 ⟨by simpa using hk, rfl⟩)

theorem grows_of {C₀ C₁ : Candidates} {b₀ b₁ : PartialBinding} {ks : List Key} (hC₁ : C₁.Ok) (h₁ : C₁.Has β)
    (ha₀ : Agrees b₀ β C₀) (ha₁ : Agrees b₁ β C₁) (hk : ∀ k, k ∈ C₁.keys ↔ k ∈ C₀.keys ∨ k ∈ ks) : Grows b₀ ks b₁ :=
  ⟨SpaceCandidates.Agrees.grows hC₁.ids h₁.1 ha₀.1 ha₁.1 fun x => by simpa using hk (.id x),
    SpaceCandidates.Agrees.grows hC₁.wires h₁.2 ha₀.2 ha₁.2 fun n => by simpa using hk (.wire n)⟩

end Candidates

theorem same_bag_map {β : Key → Name} {ets : List (Tree Key)} {R : List (Tree Name)} :
    Tree.Same ((Tree.bag ets).map β) (Tree.bag R) ↔ Multi (fun a b => Tree.Same (a.map β) b) ets R := by
  simp only [Tree.map, Tree.maps_eq, Tree.same_bag, multi_map_left_iff]

section
variable (v : ServiceV)

def OutReadable (r : Stepped v) : Prop :=
  v.event.comparable = true ∧ (∀ w, r.outcome = .halted (.resolved w) → w.1.comparable = true) ∧
    (∀ w, r.outcome = .halted (.rejected w) → w.1.comparable = true) ∧ (∀ o ∈ r.out, o.payload.1.comparable = true) ∧
    ∀ o ∈ r.out, ∀ o' ∈ r.out, o.external = o'.external → o.name = o'.name → o.payload.1 = o'.payload.1

theorem expects_comparable {r : Stepped v} (hr : OutReadable v r) (x : Input v) (a : Option String) :
    ∀ e ∈ expects v x a r, ∀ t, Expect.ty v e = some t → t.comparable = true := by
  intro e he t ht
  simp only [expects, List.mem_append, List.mem_map] at he
  rcases he with (he | ⟨ev, -, rfl⟩) | ⟨o, ho, rfl⟩
  · cases a <;> simp at he
    subst he
    rcases hout : r.outcome with _ | (_ | _ | _ | _ | _) <;> simp [Expect.ty, hout] at ht
    · subst ht; exact hr.2.1 _ hout
    · subst ht; exact hr.2.2.1 _ hout
  · simp only [Expect.ty, Option.some.injEq] at ht; subst ht; exact hr.1
  · simp only [Expect.ty, Option.some.injEq] at ht; subst ht; exact hr.2.2.2.1 o ho

theorem expects_heads {r : Stepped v} (hr : OutReadable v r) (x : Input v) (a : Option String) :
    HeadsTyped (expects v x a r) := by
  have key : ∀ e ∈ expects v x a r, (∃ to, a = some to ∧ e = .responded to r.outcome) ∨ (∃ ev, e = .applied ev) ∨
      ∃ o ∈ r.out, e = .sent o.id o.external o.name o.payload := by
    intro e he
    simp only [expects, List.mem_append, List.mem_map] at he
    rcases he with (he | ⟨ev, -, rfl⟩) | ⟨o, ho, rfl⟩
    · cases a <;> simp at he
      exact .inl ⟨_, rfl, he.symm⟩
    · exact .inr (.inl ⟨ev, rfl⟩)
    · exact .inr (.inr ⟨o, ho, rfl⟩)
  intro e he e' he' hh
  rcases key e he with ⟨to, rfl, rfl⟩ | ⟨ev, rfl⟩ | ⟨o, ho, rfl⟩ <;>
    rcases key e' he' with ⟨to', h', rfl⟩ | ⟨ev', rfl⟩ | ⟨o', ho', rfl⟩ <;>
    simp only [Expect.head, List.cons.injEq, ErlangTerm.atom.injEq, ErlangTerm.bin.injEq, reduceCtorEq, false_and, and_false] at hh
  · cases h'; rfl
  · rfl
  · have := hr.2.2.2.2 o ho o' ho' hh.2.1 hh.2.2.1
    obtain ⟨_, _⟩ := o; obtain ⟨_, _⟩ := o'
    simp_all [Expect.ty]

theorem stepIn_ok [Runnable v] {s : State v} {b : PartialBinding} {n : Nat} {l : Line} {r : Stepped v}
    {es : List (Expect v)} (h : stepIn v s b n l = .ok (r, es)) :
    ∃ x a, r = step v s x ∧ es = expects v x a r := by
  unfold stepIn at h
  split at h
  · cases h
  · cases h
  · rename_i input responseTo _
    dsimp only at h
    split at h
    · cases h
    · cases h
    · cases h; exact ⟨input, responseTo, rfl, rfl⟩

theorem readIn_request {s : State v} {b : PartialBinding} {id name : String} {c i : Wire} {x : Input v}
    {a : Option String} (h : readIn v s b (.request id name c i) = .ok (x, a)) : a = some id := by
  simp only [readIn] at h
  cases hc : dec b.ids.keyOf v.caller c <;> cases h1 : finIdx v.commands (·.name == name) <;>
    cases h2 : finIdx v.queries (·.name == name) <;>
    simp_all [Option.elim, bind, Except.bind]
  all_goals (split at h <;> simp_all)

theorem stepIn_request [Runnable v] {s : State v} {b : PartialBinding} {n : Nat} {id name : String} {c i : Wire}
    {r : Stepped v} {es : List (Expect v)} (h : stepIn v s b n (.request id name c i) = .ok (r, es)) : es ≠ [] := by
  unfold stepIn at h
  split at h
  · cases h
  · cases h
  · rename_i input responseTo hr
    rw [readIn_request v hr] at h
    dsimp only at h
    split at h
    · cases h
    · cases h
    · cases h
      simp [expects]

theorem getLast?_dropWhile {α : Type} {p : α → Bool} {y : α} (hy : p y = false) :
    (L : List α) → ((L ++ [y]).dropWhile p).getLast? = some y
  | [] => by simp [hy]
  | a :: L => by
    rw [List.cons_append, List.dropWhile_cons]
    split
    · exact getLast?_dropWhile hy L
    · simp [List.getLast?_cons]

/-- No binding reads a trace whose last line is a request: its step responds, and no line shows the response. -/
theorem Reads.responded [Runnable v] {s : State v} {b : PartialBinding} {lines : List (Nat × Line)} (h : Reads v s b lines) :
    unresponded lines = none := by
  induction h with
  | nil => rfl
  | @cons s b b' n l more r es hstep _ hm _ ih =>
    rcases List.eq_nil_or_concat more with rfl | ⟨L, ⟨m, y⟩, rfl⟩
    · cases l with
      | request id name c i =>
        obtain ⟨zs, hz, hp⟩ := hm
        have hzs : zs = [] := by simpa [window] using hp
        subst hzs
        cases es with
        | nil => exact absurd rfl (stepIn_request v hstep)
        | cons => simp [Forall2] at hz
      | _ => rfl
    · rw [List.concat_eq_append] at ih ⊢
      cases y with
      | request id name c i =>
        unfold unresponded afterWindow at ih
        rw [getLast?_dropWhile (p := fun x : Nat × Line => !x.2.isIn) rfl] at ih
        cases ih
      | _ => simp [unresponded, List.getLast?_cons]

theorem stepIn_line [Runnable v] {s : State v} {b : PartialBinding} {n m : Nat} {l : Line} {f : Fault}
    (h : stepIn v s b n l = .error (.fault m f)) : m = n := by
  unfold stepIn at h
  split at h
  · cases h
  · cases h
  · dsimp only at h
    split at h
    · cases h; rfl
    · cases h
    · cases h

theorem stepIn_bind [Runnable v] {s : State v} {C : Candidates} (hC : C.Ok) {n : Nat} {l : Line}
    (hu : C.undecidedIn l.inNames = none) {β : Binding} (hβ : C.Has β) {b : PartialBinding} (ha : Agrees b β C) :
    stepIn v s b n l = stepIn v s C.bind n l := by
  unfold stepIn
  rw [readIn_congr v (b' := C.bind) (fun x hx => SpaceCandidates.keyOf_bind hC.ids hβ.1 ha.1 fun hxC =>
      SpaceCandidates.undecidedOf_none hC.ids (Candidates.undecidedIn_id hu hx) hxC)
    (fun to hto => SpaceCandidates.keyOf_bind hC.wires hβ.2 ha.2 fun hC' =>
      SpaceCandidates.undecidedOf_none hC.wires (Candidates.undecidedIn_wire hu hto) hC')]

theorem stepIn_isIn [Runnable v] {s : State v} {b : PartialBinding} {n : Nat} {l : Line}
    (h : stepIn v s b n l ≠ .error (.malformed n .outLine)) : l.isIn = true := by
  cases l <;> first | rfl | simp [stepIn, readIn] at h

theorem FaultReads.head [Runnable v] {f : Fault} {s : State v} {b : PartialBinding} {pre : List (Nat × Line)} (h : FaultReads v f s b pre) :
    ∃ x rest, pre = x :: rest ∧ x.2.isIn = true := by
  cases h with
  | last hs => exact ⟨_, [], rfl, stepIn_isIn v (by rw [hs]; nofun)⟩
  | cons hs _ _ _ => exact ⟨_, _, rfl, stepIn_isIn v (by rw [hs]; nofun)⟩

/-- Where a reading's rest starts with an in line, the trace splits there, keeping the window before it. -/
theorem window_split : (more pre post : List (Nat × Line)) → afterWindow more = pre ++ post →
    (∃ x rest, pre = x :: rest ∧ x.2.isIn = true) →
    more = more.takeWhile (!·.2.isIn) ++ pre ++ post ∧ window (more.takeWhile (!·.2.isIn) ++ pre) = window more ∧
      afterWindow (more.takeWhile (!·.2.isIn) ++ pre) = pre
  | [], pre, post, h, ⟨x, rest, hp, _⟩ => by subst hp; simp [afterWindow] at h
  | y :: ys, pre, post, h, ⟨x, rest, hp, hx⟩ => by
    subst hp
    by_cases hy : y.2.isIn = true
    · have h' : y :: ys = x :: rest ++ post := by simpa [afterWindow, List.dropWhile_cons, hy] using h
      refine ⟨by simpa [List.takeWhile_cons, hy] using h', ?_, ?_⟩ <;> simp [window, afterWindow, hy, hx]
    · have hy' : y.2.isIn = false := by simpa using hy
      have h' : afterWindow ys = x :: rest ++ post := by simpa [afterWindow, List.dropWhile_cons, hy'] using h
      obtain ⟨h1, h2, h3⟩ := window_split ys _ post h' ⟨x, rest, rfl, hx⟩
      refine ⟨?_, ?_, ?_⟩
      · simpa [List.takeWhile_cons, hy'] using h1
      · simpa [window, List.takeWhile_cons, hy'] using h2
      · simpa [afterWindow, List.dropWhile_cons, hy'] using h3

variable {T v} [Runnable v] {stop : Option Nat} {I : State v → Prop} (hI : ∀ s x, I s → I (step v s x).state ∧ OutReadable v (step v s x))
include hI

section
variable {x : Verdict} {P : State v → PartialBinding → List (Nat × Line) → Prop} (ht : ∀ k, x ≠ .tryLimit k)
  (hd : ∀ n e a, x ≠ .differs n e a) (hnil : x = .passed → ∀ s b, P s b [])
  (herr : ∀ s b n l more, stepIn v s b n l = .error x → P s b ((n, l) :: more))
  (hcons : ∀ {s b b' n l more r es}, stepIn v s b n l = .ok (r, es) →
    Grows b (es.flatMap (Expect.keys v)) b' → Multi (LineW v b') es (window more) →
    P r.state b' (afterWindow more) → P s b ((n, l) :: more))
include ht hd hnil herr hcons

-- One mutual block proves the theorems together; `windowFrom_sound` passes the invariant on without using it.
set_option linter.unusedSectionVars false in
mutual
/-- What the search's verdict `x` rests on, where `P` follows from the trace's end, an error that is `x`, and a line
that reads: some binding of the names agrees with the candidates, and `P` holds under each bind agreeing with it. -/
theorem readFrom_sound : (lines : List (Nat × Line)) → (fuel : Nat) → (s : State v) → I s → (C : Candidates) → C.Ok →
    (readFrom v stop fuel s C lines).1 = x → ∃ β, C.Has β ∧ ∀ b, Agrees b β C → P s b lines
  | [], _, s, _, C, hC, h => by
    obtain ⟨β, hβ⟩ := hC.exists_has
    exact ⟨β, hβ, fun b _ => hnil (by simpa [readFrom] using h.symm) s b⟩
  | (n, l) :: more, fuel, s, hs, C, hC, h => by
    unfold readFrom at h
    split at h
    · rename_i ks nm hu
      obtain ⟨⟨k, hk⟩, -, fuel', h'⟩ := tryAll_of (ht n) ht _ _ h
      have hc := Candidates.undecidedIn_some hu k hk
      obtain ⟨hok, hkeys, -⟩ := Candidates.narrow_ok hC hc
      obtain ⟨β, hβ, hr⟩ := readFrom_sound ((n, l) :: more) fuel' s hs (C.narrow k nm) hok h'
      exact ⟨β, ((Candidates.narrow_has hC hc).1 hβ).1,
        fun b ha => hr b (Candidates.agrees_keys (fun x => hkeys.mem_iff.symm) ha)⟩
    · rename_i hu
      split at h
      · rename_i e he
        dsimp only at h; subst h
        obtain ⟨β, hβ⟩ := hC.exists_has
        exact ⟨β, hβ, fun b ha => herr s b n l more ((stepIn_bind v hC hu hβ ha).trans he)⟩
      · rename_i r es hstep
        dsimp only at h
        split at h
        · exact absurd h.symm (hd _ _ _)
        · rename_i ets hets
          split at h
          · exact absurd h.symm (hd _ _ _)
          rename_i R hR
          split at h
          · rename_i C₁ hC₁
            obtain ⟨hok₁, hkeys₁, hnames₁, -⟩ := Candidates.addNew_ok (β := default) hC hC₁
            obtain ⟨y, a, hry, hes⟩ := stepIn_ok v hstep
            have hIr := hI s y hs
            rw [← hry] at hIr
            obtain ⟨β, hβ, hsame, hr⟩ := windowFrom_sound fuel n _ r.state hIr.1 C₁ ets R (afterWindow more) h
              (fun h => hd _ _ _ h) hok₁ (fun k hk => (hkeys₁ k).2 (.inr hk)) (fun x hx => (hnames₁ x).2 (.inr hx))
            have hβC : C.Has β := (Candidates.addNew_ok (β := β) hC hC₁).2.2.2 hβ
            refine ⟨β, hβC, fun b ha => ?_⟩
            have ha₁ : Agrees (Candidates.bindOf β C₁) β C₁ := Candidates.bindOf_agrees
            have hks : ∀ k, k ∈ C₁.keys ↔ k ∈ C.keys ∨ k ∈ es.flatMap (Expect.keys v) :=
              fun k => by rw [← leavess_ets hets]; exact hkeys₁ k
            have hg := Candidates.grows_of hok₁ hβ ha ha₁ hks
            refine hcons ((stepIn_bind v hC hu hβC ha).trans hstep) hg ?_ (hr _ ha₁)
            refine Multi.imp_mem (fun e he l _ hw => lineW_of_treeW (β := β) hg.one
              (fun k hk => hg.covers k (List.mem_flatMap.2 ⟨e, he, hk⟩)) (expects_comparable v hIr.2 y a e (hes ▸ he))
              (treeW_congr (fun k hk => ?_) hw))
              (reading_sound (hes ▸ expects_heads v hIr.2 y a) hR hets (same_bag_map.1 hsame))
            exact (Candidates.name_eq hok₁ hβ ha₁ ((hks k).2 (.inr (List.mem_flatMap.2 ⟨e, he, hk⟩)))).symm
          · exact absurd h.symm (hd _ _ _)
termination_by lines _ _ _ C => (lines.length, 1, C.weight)
decreasing_by
  · exact Prod.Lex.right _ (Prod.Lex.right _ (Candidates.narrow_lt hc))
  · have := afterWindow_length more
    simp only [List.length_cons]
    rcases Nat.lt_or_eq_of_le this with h | h
    · exact Prod.Lex.left _ _ (by omega)
    · rw [h]; exact Prod.Lex.left _ _ (by omega)
theorem windowFrom_sound : (fuel n : Nat) → (fail : Verdict) → (s : State v) → I s → (C : Candidates) →
    (ets : List (Tree Key)) → (R : List (Tree Name)) → (rest : List (Nat × Line)) →
    (windowFrom v stop fuel n fail s C ets R rest).1 = x → x ≠ fail → C.Ok →
    (∀ k ∈ Tree.leavess ets, k ∈ C.keys) → (∀ x ∈ Tree.leavess R, x ∈ C.names) →
    ∃ β, C.Has β ∧ Tree.Same ((Tree.bag ets).map β.name) (Tree.bag R) ∧ ∀ b, Agrees b β C → P s b rest
  | fuel, n, fail, s, hs, C, ets, R, rest, h, hf, hC, hes, hRs => by
    unfold windowFrom at h
    split at h
    · rename_i C' hw
      obtain ⟨hok, hk, -, -⟩ := Candidates.window_done (β := default) hC hes hRs hw
      obtain ⟨β, hβ, hr⟩ := readFrom_sound rest fuel s hs C' hok h
      obtain ⟨h1, h2⟩ := ((Candidates.window_done (β := β) hC hes hRs hw).2.2.2).1 hβ
      exact ⟨β, h1, h2, fun b ha => hr b (Candidates.agrees_keys (fun x => hk.mem_iff.symm) ha)⟩
    · exact absurd h.symm hf
    · rename_i k ns hw
      obtain ⟨⟨nm, hnm⟩, -, fuel', h'⟩ := tryAll_of hf ht _ _ h
      have hc := Candidates.window_decide hw nm hnm
      obtain ⟨hok, hkeys, hnames⟩ := Candidates.narrow_ok hC hc
      obtain ⟨β, hβ, hs', hr⟩ := windowFrom_sound fuel' n fail s hs (C.narrow k nm) ets R rest h' hf hok
        (fun x hx => hkeys.mem_iff.2 (hes x hx)) (fun x hx => hnames.mem_iff.2 (hRs x hx))
      exact ⟨β, ((Candidates.narrow_has hC hc).1 hβ).1, hs',
        fun b ha => hr b (Candidates.agrees_keys (fun x => hkeys.mem_iff.symm) ha)⟩
termination_by _ _ _ _ _ C _ _ rest => (rest.length, 2, C.weight)
decreasing_by
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
  · exact Prod.Lex.right _ (Prod.Lex.right _ (Candidates.narrow_lt hc))
end

end

theorem readFrom_passed {lines : List (Nat × Line)} {fuel : Nat} {s : State v} (hs : I s) {C : Candidates}
    (hC : C.Ok) (h : (readFrom v stop fuel s C lines).1 = .passed) :
    ∃ β, C.Has β ∧ ∀ b, Agrees b β C → Reads v s b lines :=
  readFrom_sound hI (x := .passed) (fun _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ => .nil)
    (fun _ _ _ _ _ he => absurd rfl (stepIn_error he)) .cons lines fuel s hs C hC h

/-- A fault verdict: under each bind agreeing with a binding of the candidates, the trace's lines up to the faulting
one read, and that one faults by the verdict's fault. -/
theorem readFrom_fault {lines : List (Nat × Line)} {fuel m : Nat} {f : Fault} {s : State v} (hs : I s) {C : Candidates}
    (hC : C.Ok) (h : (readFrom v stop fuel s C lines).1 = .fault m f) :
    ∃ β, C.Has β ∧ ∀ b, Agrees b β C → ∃ pre post, lines = pre ++ post ∧ FaultReads v f s b pre :=
  readFrom_sound hI (x := .fault m f) (P := fun s b lines => ∃ pre post, lines = pre ++ post ∧ FaultReads v f s b pre)
    (fun _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun h => nomatch h)
    (fun _ _ n l more he => ⟨[(n, l)], more, rfl, .last (stepIn_line v he ▸ he)⟩)
    (fun {_ _ _ n l more _ _} hst hg hm ⟨pre, post, hpp, hfr⟩ => by
      obtain ⟨h1, h2, h3⟩ := window_split more pre post hpp (FaultReads.head v hfr)
      refine ⟨(n, l) :: (more.takeWhile (!·.2.isIn) ++ pre), post, (congrArg ((n, l) :: ·) h1).trans (by simp),
        .cons hst hg ?_ ?_⟩
      · rw [h2]; exact hm
      · rw [h3]; exact hfr)
    lines fuel s hs C hC h


end

theorem PartialBinding.name_inj {b : PartialBinding} {β : Binding} (h : b.OneToOne) {a c : Key} (ha : b.Binds a) (hc : b.Binds c)
    (he : b.name β a = b.name β c) : a = c := by
  cases a with
  | id x =>
    cases c with
    | id y =>
      obtain ⟨t, ht⟩ := ha; obtain ⟨t', ht'⟩ := hc
      rw [PartialBinding.name_id h ht, PartialBinding.name_id h ht'] at he
      cases he; rw [h.ids.names x y t ht ht']
    | wire _ => simp [PartialBinding.name, Binding.name] at he
  | wire n =>
    cases c with
    | wire m =>
      obtain ⟨t, ht⟩ := ha; obtain ⟨t', ht'⟩ := hc
      rw [PartialBinding.name_wire h ht, PartialBinding.name_wire h ht'] at he
      cases he; rw [h.wires.names n m t ht ht']
    | id _ => simp [PartialBinding.name, Binding.name] at he

theorem PartialBinding.binds_of_agrees {b : PartialBinding} {β : Binding} {C : Candidates} (ha : Agrees b β C) {k : Key} (hk : k ∈ C.keys) :
    b.Binds k := by
  cases k with
  | id x => exact ⟨_, (ha.1 x _).2 ⟨by simpa using hk, rfl⟩⟩
  | wire n => exact ⟨_, (ha.2 n _).2 ⟨by simpa using hk, rfl⟩⟩

theorem PartialBinding.binds_mono {b b' : PartialBinding} (hi : ∀ p ∈ b.ids, p ∈ b'.ids) (hw : ∀ p ∈ b.wires, p ∈ b'.wires) {k : Key}
    (h : b.Binds k) : b'.Binds k := by
  cases k with
  | id x => obtain ⟨t, ht⟩ := h; exact ⟨t, hi _ ht⟩
  | wire n => obtain ⟨t, ht⟩ := h; exact ⟨t, hw _ ht⟩

section
variable (v : ServiceV) {stop : Option Nat}

theorem windowFrom_complete [Runnable v] {fail : Verdict} {n : Nat} {s : State v} {b' : PartialBinding} {rest : List (Nat × Line)}
    {ets : List (Tree Key)} {R : List (Tree Name)}
    (ih : ∀ C β, C.Ok → C.Has β → Agrees b' β C → ∀ fuel, (readFrom v stop fuel s C rest).1.settled stop = true) :
    ∀ (w : Nat) (C : Candidates) (β : Binding), C.weight = w → C.Ok → C.Has β → Agrees b' β C →
    (∀ k ∈ Tree.leavess ets, k ∈ C.keys) → (∀ x ∈ Tree.leavess R, x ∈ C.names) →
    Tree.Same ((Tree.bag ets).map β.name) (Tree.bag R) →
    ∀ fuel, (windowFrom v stop fuel n fail s C ets R rest).1.settled stop = true := by
  intro w
  induction w using Nat.strongRecOn with
  | _ w iw =>
  intro C β hw hC hβ ha hes hRs hs fuel
  rcases Candidates.window_complete hC hes hRs hβ hs with ⟨C', hC', hβ'⟩ | ⟨k, ns, hd, hnm⟩
  · unfold windowFrom
    split
    · rename_i C'' heq
      rw [hC'] at heq; cases heq
      obtain ⟨hok, hk, -, -⟩ := Candidates.window_done (β := β) hC hes hRs hC'
      exact ih C' β hok hβ' (Candidates.agrees_keys (fun x => hk.mem_iff.symm) ha) fuel
    · rename_i heq; rw [hC'] at heq; cases heq
    · rename_i heq; rw [hC'] at heq; cases heq
  · have hc := Candidates.window_decide hd _ hnm
    obtain ⟨hok, hkeys, hnames⟩ := Candidates.narrow_ok hC hc
    have hsub := fun fuel => iw _ (hw ▸ Candidates.narrow_lt hc) (C.narrow k (β.str k)) β rfl hok
      ((Candidates.narrow_has hC hc).2 ⟨hβ, rfl⟩) (Candidates.agrees_keys (fun x => hkeys.mem_iff.symm) ha)
      (fun x hx => hkeys.mem_iff.2 (hes x hx)) (fun x hx => hnames.mem_iff.2 (hRs x hx)) hs fuel
    unfold windowFrom
    split
    · rename_i heq; rw [hd] at heq; cases heq
    · rename_i heq; rw [hd] at heq; cases heq
    · rename_i k' ns' heq
      rw [hd] at heq; cases heq
      exact tryAll_complete (a := ⟨β.str k, hnm⟩) hsub _ (List.mem_attach _ _) fuel

/-- The search settles on a line for a bind once it settles for every candidate set that decides the line's names. -/
theorem readFrom_narrow [Runnable v] {s : State v} {b : PartialBinding} {n : Nat} {l : Line} {more : List (Nat × Line)}
    (hd : ∀ C β, C.Ok → C.Has β → Agrees b β C → C.undecidedIn l.inNames = none →
      ∀ fuel, (readFrom v stop fuel s C ((n, l) :: more)).1.settled stop = true) :
    ∀ C β, C.Ok → C.Has β → Agrees b β C → ∀ fuel, (readFrom v stop fuel s C ((n, l) :: more)).1.settled stop = true := by
  suffices key : ∀ w C β, C.weight = w → C.Ok → C.Has β → Agrees b β C →
      ∀ fuel, (readFrom v stop fuel s C ((n, l) :: more)).1.settled stop = true from
    fun C β hC hβ ha fuel => key _ C β rfl hC hβ ha fuel
  intro w
  induction w using Nat.strongRecOn with
  | _ w iw =>
  intro C β hw hC hβ ha fuel
  by_cases hu : C.undecidedIn l.inNames = none
  · exact hd C β hC hβ ha hu fuel
  unfold readFrom
  split
  · rename_i ks nm hu
    obtain ⟨k, hk, hkn⟩ := Candidates.undecidedIn_has hβ hu
    have hc := Candidates.undecidedIn_some hu k hk
    obtain ⟨hok, hkeys, -⟩ := Candidates.narrow_ok hC hc
    exact tryAll_complete (a := ⟨k, hk⟩) (fun fuel => iw _ (hw ▸ Candidates.narrow_lt hc) _ β rfl hok
      ((Candidates.narrow_has hC hc).2 ⟨hβ, hkn⟩) (Candidates.agrees_keys (fun x => hkeys.mem_iff.symm) ha) fuel)
      _ (List.mem_attach _ _) fuel
  · rename_i hu'; exact absurd hu' hu

/-- A line that reads settles the search once its rest does, for every candidate set deciding its names. -/
theorem readFrom_step [Runnable v] {I : State v → Prop}
    (hI : ∀ s x, I s → I (step v s x).state ∧ OutReadable v (step v s x)) {s : State v} {b b' : PartialBinding} {n : Nat}
    {l : Line} {more : List (Nat × Line)} {r : Stepped v} {es : List (Expect v)} (hs : I s)
    (hstep : stepIn v s b n l = .ok (r, es)) (hgrow : Grows b (es.flatMap (Expect.keys v)) b')
    (hm : Multi (LineW v b') es (window more))
    (ih : ∀ C β, C.Ok → C.Has β → Agrees b' β C →
      ∀ fuel, (readFrom v stop fuel r.state C (afterWindow more)).1.settled stop = true) :
    ∀ C β, C.Ok → C.Has β → Agrees b β C → C.undecidedIn l.inNames = none →
      ∀ fuel, (readFrom v stop fuel s C ((n, l) :: more)).1.settled stop = true := by
  intro C β hC hβ ha hu fuel
  obtain ⟨x, a, hrx, hes⟩ := stepIn_ok v hstep
  have hIr := hI s x hs
  rw [← hrx] at hIr
  unfold readFrom
  split
  · rename_i hu'; rw [hu] at hu'; cases hu'
  · rw [(stepIn_bind v hC hu hβ ha).symm.trans hstep]
    dsimp only
    have hone := hgrow.one
    have hβ' : ∀ k ∈ C.keys, β.name k = b'.name β k := by
      intro k hk
      cases k with
      | id x => exact (PartialBinding.name_id hone (hgrow.ids.keeps _ ((ha.1 x _).2 ⟨by simpa using hk, rfl⟩))).symm
      | wire m => exact (PartialBinding.name_wire hone (hgrow.wires.keeps _ ((ha.2 m _).2 ⟨by simpa using hk, rfl⟩))).symm
    have hβ₀ := Candidates.Has.congr hβ' hβ
    have ha₀ := Candidates.agrees_congr hβ' ha
    obtain ⟨ets, hets, R, hR, hsame⟩ := reading_complete (hes ▸ expects_heads v hIr.2 x a)
      (Multi.imp (fun _ _ h => treeW_of_lineW hone h) hm)
    rw [hets]
    dsimp only
    have hks := leavess_ets hets
    have hsame' := same_bag_map.2 hsame
    have hperm : (Tree.leavess ets).map (b'.name β) |>.Perm (Tree.leavess R) := by
      have := hsame'.leaves
      simpa [Tree.leaves_map, Tree.leaves] using this
    have bindsC₀ : ∀ k ∈ C.keys, b'.Binds k := fun k hk =>
      PartialBinding.binds_mono hgrow.ids.keeps hgrow.wires.keeps (PartialBinding.binds_of_agrees ha₀ hk)
    have bindsK : ∀ k ∈ Tree.leavess ets, b'.Binds k := fun k hk => hgrow.covers k (hks ▸ hk)
    obtain ⟨C₁, hC₁, hβ₁⟩ := Candidates.addNew_complete hβ₀ (ks := Tree.leavess ets) (ns := Tree.leavess R)
      (fun a ha' c hc he => by
        have ba := (List.mem_append.1 ha').elim (bindsC₀ a) (bindsK a)
        have bc := (List.mem_append.1 hc).elim (bindsC₀ c) (bindsK c)
        exact PartialBinding.name_inj hone ba bc he)
      (fun k hk => hperm.mem_iff.1 (List.mem_map_of_mem hk))
      (fun x hx => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (hperm.mem_iff.2 hx)
        exact ⟨k, List.mem_append_right _ hk, rfl⟩)
    obtain ⟨hok₁, hkeys₁, hnames₁, -⟩ := Candidates.addNew_ok (β := b'.over β) hC hC₁
    have ha₁ : Agrees b' (b'.over β) C₁ := by
      have binds1 : ∀ k ∈ C₁.keys, b'.Binds k := fun k hk => ((hkeys₁ k).1 hk).elim (bindsC₀ k) (bindsK k)
      refine ⟨SpaceCandidates.agrees_self hone.ids (fun x hx => binds1 (.id x) (by simpa using hx)) fun p hp => ?_,
        SpaceCandidates.agrees_self hone.wires (fun n hn => binds1 (.wire n) (by simpa using hn)) fun p hp => ?_⟩
      · have := (hkeys₁ (.id p.1)).2 ((hgrow.ids.new p hp).imp (fun hp => by simpa using ((ha₀.1 p.1 p.2).1 hp).1)
          fun hp => hks ▸ Key.mem_ids.1 hp)
        simpa using this
      · have := (hkeys₁ (.wire p.1)).2 ((hgrow.wires.new p hp).imp (fun hp => by simpa using ((ha₀.2 p.1 p.2).1 hp).1)
          fun hp => hks ▸ Key.mem_wires.1 hp)
        simpa using this
    rw [hR]
    dsimp only
    rw [hC₁]
    exact windowFrom_complete v ih _ C₁ (b'.over β) rfl hok₁ hβ₁ ha₁ (fun k hk => (hkeys₁ k).2 (.inr hk))
      (fun x hx => (hnames₁ x).2 (.inr hx)) hsame' fuel

theorem readFrom_complete [Runnable v] {I : State v → Prop}
    (hI : ∀ s x, I s → I (step v s x).state ∧ OutReadable v (step v s x)) {s : State v} {b : PartialBinding}
    {lines : List (Nat × Line)} (h : Reads v s b lines) :
    I s → ∀ C β, C.Ok → C.Has β → Agrees b β C → ∀ fuel, (readFrom v stop fuel s C lines).1.settled stop = true := by
  induction h with
  | nil => intro _ _ _ _ _ _ _; simp [readFrom, Verdict.settled]
  | @cons s b b' n l more r es hstep hgrow hm _ ih =>
    intro hs
    obtain ⟨x, a, hrx, -⟩ := stepIn_ok v hstep
    have hIr := hI s x hs
    rw [← hrx] at hIr
    exact readFrom_narrow v (readFrom_step v hI hs hstep hgrow hm (ih hIr.1))

theorem getLast?_afterWindow {more : List (Nat × Line)} (n : Nat) (l : Line) (h : afterWindow more ≠ []) :
    (afterWindow more).getLast? = ((n, l) :: more).getLast? := by
  obtain ⟨t, ht⟩ := List.dropWhile_suffix (fun x : Nat × Line => !x.2.isIn) (l := more)
  unfold afterWindow at h ⊢
  have he : (n, l) :: more = ((n, l) :: t) ++ more.dropWhile (fun x : Nat × Line => !x.2.isIn) := by
    rw [List.cons_append, ht]
  rw [he, List.getLast?_append]
  cases hg : (more.dropWhile fun x : Nat × Line => !x.2.isIn).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hg) h
  | some _ => rfl

/-- A trace that faults by a bind at its last line, `stop`: the search settles for that bind. -/
theorem readFrom_fault_complete [Runnable v] {I : State v → Prop}
    (hI : ∀ s x, I s → I (step v s x).state ∧ OutReadable v (step v s x)) {f : Fault} {s : State v} {b : PartialBinding}
    {lines : List (Nat × Line)} (h : FaultReads v f s b lines) :
    lines.getLast?.map Prod.fst = stop → I s →
      ∀ C β, C.Ok → C.Has β → Agrees b β C → ∀ fuel, (readFrom v stop fuel s C lines).1.settled stop = true := by
  induction h with
  | @last s b n l hst =>
    intro hlast _
    refine readFrom_narrow v (fun C β hC hβ ha hu fuel => ?_)
    unfold readFrom
    split
    · rename_i hu'; rw [hu] at hu'; cases hu'
    · rw [(stepIn_bind v hC hu hβ ha).symm.trans hst]
      simp [Verdict.settled, ← hlast]
  | @cons s b b' n l more r es hstep hgrow hm hfr ih =>
    intro hlast hs
    obtain ⟨y, rest, hy, -⟩ := FaultReads.head v hfr
    have hlast' : (afterWindow more).getLast?.map Prod.fst = stop := by
      rw [getLast?_afterWindow n l (by rw [hy]; nofun)]; exact hlast
    obtain ⟨x, a, hrx, -⟩ := stepIn_ok v hstep
    have hIr := hI s x hs
    rw [← hrx] at hIr
    exact readFrom_narrow v (readFrom_step v hI hs hstep hgrow hm (ih hlast' hIr.1))

theorem Candidates.ok_empty : Candidates.Ok {} :=
  ⟨⟨by simp [SpaceCandidates.keys], by simp [SpaceCandidates.names], by simp⟩,
    ⟨by simp [SpaceCandidates.keys], by simp [SpaceCandidates.names], by simp⟩⟩

theorem Candidates.has_empty (β : Binding) : Candidates.Has β {} :=
  ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

theorem agrees_empty (β : Binding) : Agrees {} β {} :=
  ⟨by simp [SpaceCandidates.Agrees, SpaceCandidates.keys], by simp [SpaceCandidates.Agrees, SpaceCandidates.keys]⟩

theorem readFrom_iff_of [Runnable v] {I : State v → Prop}
    (hI : ∀ s x, I s → I (step v s x).state ∧ OutReadable v (step v s x)) {s0 : State v} (h0 : I s0)
    (tryLimit : Nat) (lines : List (Nat × Line)) (hstop : Reads v s0 {} lines → stop = none)
    (h : ∀ k, (readFrom v stop tryLimit s0 {} lines).1 ≠ .tryLimit k) :
    (readFrom v stop tryLimit s0 {} lines).1 = .passed ↔ Reads v s0 {} lines := by
  refine ⟨fun hp => ?_, fun hr => ?_⟩
  · obtain ⟨β, -, hr⟩ := readFrom_passed hI h0 Candidates.ok_empty hp
    exact hr {} (agrees_empty β)
  · have hn := hstop hr
    subst hn
    have := readFrom_complete v (stop := none) hI hr h0 {} default Candidates.ok_empty (Candidates.has_empty _)
      (agrees_empty _) tryLimit
    revert this h
    cases (readFrom v none tryLimit s0 {} lines).1 <;> simp [Verdict.settled]


/-- The search's fault verdict: under a bind of the trace's names, its lines up to the faulting one read, and that
one faults by the verdict's fault. -/
theorem readFrom_fault_of [Runnable v] {I : State v → Prop}
    (hI : ∀ s x, I s → I (step v s x).state ∧ OutReadable v (step v s x)) {s0 : State v} (h0 : I s0)
    {tryLimit m : Nat} {f : Fault} {lines : List (Nat × Line)} (h : (readFrom v stop tryLimit s0 {} lines).1 = .fault m f) :
    ∃ pre post, lines = pre ++ post ∧ FaultReads v f s0 {} pre := by
  obtain ⟨β, -, hr⟩ := readFrom_fault hI h0 Candidates.ok_empty h
  exact hr {} (agrees_empty β)

/-- A trace that faults by a bind at its last line, a request: the search, stopping there, gives a fault at that
line unless it runs out of tries. -/
theorem readFrom_of_faultReads [Runnable v] {I : State v → Prop}
    (hI : ∀ s x, I s → I (step v s x).state ∧ OutReadable v (step v s x)) {s0 : State v} (h0 : I s0)
    {f : Fault} {lines : List (Nat × Line)} {n : Nat} (h : FaultReads v f s0 {} lines) (hn : unresponded lines = some n)
    (tryLimit : Nat) (ht : ∀ k, (readFrom v (unresponded lines) tryLimit s0 {} lines).1 ≠ .tryLimit k) :
    ∃ f', (readFrom v (unresponded lines) tryLimit s0 {} lines).1 = .fault n f' := by
  have hlast : lines.getLast?.map Prod.fst = unresponded lines := by
    unfold unresponded at hn ⊢
    split at hn
    · rename_i n' _ _ _ _ _ hl; rw [hl]; rfl
    · cases hn
  have hs := readFrom_fault_complete v hI h hlast h0 {} default Candidates.ok_empty (Candidates.has_empty _)
    (agrees_empty _) tryLimit
  revert hs ht
  cases hv : (readFrom v (unresponded lines) tryLimit s0 {} lines).1 with
  | passed =>
    obtain ⟨β, -, hr⟩ := readFrom_passed hI h0 Candidates.ok_empty hv
    rw [Reads.responded v (hr {} (agrees_empty β))] at hn
    cases hn
  | fault m f' =>
    intro _ hs
    simp only [Verdict.settled, hn, beq_iff_eq, Option.some.injEq] at hs
    exact ⟨f', by rw [hs]⟩
  | tryLimit k => intro ht; exact absurd rfl (ht k)
  | differs | notEnabled | malformed => intro _ hs; simp [Verdict.settled] at hs

end

end Tazuna.Trace
