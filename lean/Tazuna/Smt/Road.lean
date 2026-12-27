import Tazuna.Smt.Term

namespace Tazuna.Smt

deriving instance Hashable for SmtSort

inductive Part : SmtSort → SmtSort → Type where
  | is (d k : Nat) : Part (.dt d) .bool
  | sel (s : SmtSort) (d k j : Nat) : Part (.dt d) s
  deriving DecidableEq, Hashable

inductive Road : SmtSort → SmtSort → Type where
  | nil {s : SmtSort} : Road s s
  | cons {s n m : SmtSort} (p : Part s n) (rest : Road n m) : Road s m
  deriving DecidableEq, Hashable

/-- Where the value of a read is asked for: everywhere, where constructor `k` built it, or where the flag it holds is
true. -/
inductive Need : SmtSort → Type where
  | always {s : SmtSort} : Need s
  | ifBuilt (d k : Nat) : Need (.dt d)
  | ifFlag (d k j : Nat) : Need (.dt d)
  deriving DecidableEq, Hashable

def Need.flag? : {s : SmtSort} → Need s → Option (Part s .bool)
  | _, always => none
  | _, ifBuilt d k => some (.is d k)
  | _, ifFlag d k j => some (.sel .bool d k j)

def Val.is (v : Val) (d k : Nat) : Bool := match v with
  | .ctor d' k' _ => d' == d && k' == k
  | _ => false

def Part.val (M : SolverModel) : {s n : SmtSort} → Part s n → Val → Val
  | _, _, is d k, v => .bool (v.is d k)
  | _, _, sel _ d k j, v => M.sel d k j v

def Road.val (M : SolverModel) : {s m : SmtSort} → Road s m → Val → Val
  | _, _, .nil, v => v
  | _, _, .cons p r, v => Road.val M r (p.val M v)

def Road.snoc : {s n : SmtSort} → Road s n → {m : SmtSort} → Part n m → Road s m
  | _, _, .nil, _, p => .cons p .nil
  | _, _, .cons q r, _, p => .cons q (r.snoc p)

theorem Road.val_snoc (M : SolverModel) : {s n : SmtSort} → (q : Road s n) → {m : SmtSort} → (p : Part n m) →
    (v : Val) → Road.val M (q.snoc p) v = p.val M (Road.val M q v)
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons _ r, _, p, _ => Road.val_snoc M r p _

theorem Road.at_val (M : SolverModel) (vs : List Val) : {s m : SmtSort} → (q : Road s m) → (v : Val) →
    Road.val (M.at vs) q v = Road.val M q v
  | _, _, .nil, _ => rfl
  | _, _, .cons _ r, _ => (Road.at_val M vs r _).trans rfl

def Need.Asks {s : SmtSort} (w : Need s) (M : SolverModel) (v : Val) : Prop :=
  ∀ p ∈ w.flag?, (p.val M v).toBool = true

theorem Need.asks_always {s : SmtSort} {M : SolverModel} {v : Val} : (Need.always (s := s)).Asks M v :=
  fun _ h => nomatch h

end Tazuna.Smt
