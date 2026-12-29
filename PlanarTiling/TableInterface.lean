import PlanarTiling.CompactGeometry

/-! Integer representatives for Lemma 2.1. A periodic predicate on triples
represents a finite selection from Z/4 x (Z/11025)^2. -/

namespace PlanarTiling.Table
open CompactMasks

def Allowed (t : Bool) (m : ℤ) : Prop :=
  if t then m%9 < 3 ∧ m%25 < 5 ∧ m%7 = 0 else m%3 = 0 ∧ m%5 = 0 ∧ m%49 < 7

def Select (E : ℤ → ℤ → ℤ → Prop) (t : Bool) (m r : ℤ) (n : ℕ) : Prop :=
  n ∈ indices t ∧ E (m-n) (if t then r+(m-n) else r) (if t then r else r-(m-n))

/-- On row r of table t there is exactly one column over m iff m lies
outside the forbidden set. Its first digit is independent of the row. -/
structure Good (E : ℤ → ℤ → ℤ → Prop) : Prop where
  select_unique (t : Bool) (m r : ℤ) (hm : ¬ Allowed t m) : ∃! n, Select E t m r n
  select_off {t : Bool} {m r : ℤ} {n : ℕ} (h : Select E t m r n) : ¬ Allowed t m
  select_same {t : Bool} {m r r' : ℤ} {n n' : ℕ}
    (h : Select E t m r n) (h' : Select E t m r' n') : n%4 = n'%4
  entry_congr {x x' y y' z z' : ℤ} (h : x%4=x'%4) (i : y%11025=y'%11025)
    (j : z%11025=z'%11025) : E x y z ↔ E x' y' z'

end PlanarTiling.Table
