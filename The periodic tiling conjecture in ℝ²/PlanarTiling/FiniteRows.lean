import PlanarTiling.FinitePartitions

/-! # A finite set of triples and its two row partitions -/
noncomputable section
namespace PlanarTiling.Table.FiniteModel
open scoped Classical

/-- Given row r and a difference (ξ,y), the two equations
w_t = r and w₀ - w₁ = y determine this triple. -/
def triple (t : Bool) (r : J) (ξ y : ℤ) : Triple :=
  (digit ξ,residue (if t then r.val+y else r.val),
    residue (if t then r.val else (r.val:ℤ)-y))

/-- The two row partitions use *one and the same* finite set of triples. -/
def represents (D : Finset Triple) (t : Bool) (r : J) (z : Point)
    (p : Point × Triple) : Prop :=
  mask t p.1 ∧ p.2 ∈ D ∧
    p.2 = triple t r ((z.1.val:ℤ)-p.1.1.val) ((z.2.val:ℤ)-p.1.2.val)

structure Partitions (D : Finset Triple) : Prop where
  outside (t : Bool) (r : J) (z : Point) (hz : ¬ Allowed t z.2.val) :
    ∃! p, represents D t r z p
  excluded (t : Bool) (r : J) (z : Point) (p : Point × Triple)
    (h : represents D t r z p) : ¬ Allowed t z.2.val
  common_digit (t : Bool) (r s : J) (z : Point) (p q : Point × Triple)
    (h : represents D t r z p) (h' : represents D t s z q) : p.1.1 = q.1.1

variable {E : ℤ → ℤ → ℤ → Prop}

def entries (E : ℤ → ℤ → ℤ → Prop) : Finset Triple :=
  (Set.toFinite {p : Triple | E p.1.val p.2.1.val p.2.2.val}).toFinset

theorem triple_mem (he : Good E) (t : Bool) (r : J) (x : ℤ) :
    triple t r x x ∈ entries E ↔
      E x (if t then r.val+x else r.val) (if t then r.val else (r.val:ℤ)-x) := by
  simp only [entries,Set.Finite.mem_toFinset,Set.mem_setOf_eq,triple,digit_val,residue_val]
  apply he.entry_congr <;> simp

theorem triple_diff (t : Bool) (r : J) (m n : ℤ) :
    triple t r (((point m).1.val:ℤ)-(point n).1.val)
      (((point m).2.val:ℤ)-(point n).2.val) = triple t r (m-n) (m-n) := by
  simp only [point,digit_val,residue_val,triple]
  apply Prod.ext
  · apply Fin.ext
    simp only [digit]
    omega
  apply Prod.ext <;> apply Fin.ext <;> simp only [residue] <;> split <;> omega

def solution (t : Bool) (r : J) (m : ℤ) (n : ℕ) : Point × Triple :=
  (point n,triple t r (m-n) (m-n))

theorem represents_iff (he : Good E) (t : Bool) (r : J) (m : ℤ) (p : Point × Triple) :
    represents (entries E) t r (point m) p ↔ ∃ n, Select E t m r.val n ∧ solution t r m n = p := by
  constructor
  · rintro ⟨hm,hd,hp⟩
    obtain ⟨n,hn,en⟩ := mask_point.mp hm
    rw [← en,triple_diff] at hp
    rw [hp,triple_mem he] at hd
    exact ⟨n,⟨hn,hd⟩,Prod.ext en hp.symm⟩
  rintro ⟨n,⟨hn,hd⟩,rfl⟩
  unfold represents solution
  dsimp only
  refine ⟨mask_point.mpr ⟨n,hn,rfl⟩,?_,(triple_diff t r m n).symm⟩
  rw [triple_mem he]
  exact hd

theorem finite_partitions (he : Good E) : Partitions (entries E) := by
  constructor
  · intro t r z hz
    obtain ⟨m,rfl⟩ := point_surj z
    have h := mt (project_allowed t m).mpr hz
    obtain ⟨n,hn,hu⟩ := he.select_unique t m r.val h
    refine ⟨_,(represents_iff he _ _ _ _).mpr ⟨n,hn,rfl⟩,?_⟩
    intro p hp
    obtain ⟨b,hb,rfl⟩ := (represents_iff he _ _ _ _).mp hp
    rw [hu b hb]
  · intro t r z p hp
    obtain ⟨m,rfl⟩ := point_surj z
    obtain ⟨_,hn,_⟩ := (represents_iff he _ _ _ _).mp hp
    exact mt (project_allowed t m).mp (he.select_off hn)
  intro t r s z p q hp hq
  obtain ⟨m,rfl⟩ := point_surj z
  obtain ⟨n,hn,rfl⟩ := (represents_iff he _ _ _ _).mp hp
  obtain ⟨n',hn',rfl⟩ := (represents_iff he _ _ _ _).mp hq
  have h := he.select_same hn hn'
  change digit n = digit n'
  apply Fin.ext
  simp only [digit]
  omega

end PlanarTiling.Table.FiniteModel
