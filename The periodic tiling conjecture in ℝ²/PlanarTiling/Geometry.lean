import PlanarTiling.Obstruction

/-! Section 2. The individual rectangular columns, including the
empty second interval at n = 0. -/

noncomputable section
open Set MeasureTheory
namespace PlanarTiling
open Masks

theorem alpha_range : 0 < alpha ∧ alpha < 1 := by
  have h := Real.sqrt_pos.mpr (show (0:ℝ) < 2 by norm_num)
  have u := (Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 2)).mpr
    (by norm_num : (2:ℝ) < 2^2)
  unfold alpha
  constructor <;> linarith

theorem D_pos : 0 < (D : ℝ) := by rw [parameters.2.2.2]; norm_num

theorem offset_range (n : ℕ) (h : n ≤ N) :
    0 ≤ beta*n ∧ beta*n < 1/(D : ℝ) := by
  have hN : 0 < (N : ℝ) := by rw [parameters.2.2.1]; norm_num
  have hD := D_pos
  have ha := alpha_range
  have hb : 0 < beta := div_pos ha.1 (mul_pos hD hN)
  have hn : (n : ℝ) ≤ N := by exact_mod_cast h
  refine ⟨mul_nonneg hb.le (Nat.cast_nonneg _), ?_⟩
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hn hb.le)
  rw [beta, ← div_div, div_mul_cancel₀ _ hN.ne']
  exact div_lt_div_of_pos_right ha.2 hD

theorem distinct_cells (t : Bool) (n : ℕ) : cell' t n ≠ cell t n := by
  have h := (cell_crt t n).1
  rw [parameters.2.2.2] at h
  unfold cell'
  rw [parameters.2.1, parameters.2.2.2]
  omega

def leftX (t : Bool) (n : ℕ) : ℝ := n + if t then alpha else 0
def rightX (t : Bool) (n : ℕ) : ℝ := n + if t then 1 else alpha

def bottom (t : Bool) (n : ℕ) (j : Bool) : ℝ :=
  if j then height t + (cell' t n : ℝ)/D
  else height t + (cell t n : ℝ)/D + beta*n

def topY (t : Bool) (n : ℕ) (j : Bool) : ℝ :=
  if j then height t + (cell' t n : ℝ)/D + beta*n
  else height t + ((cell t n : ℝ)+1)/D

def piece (t : Bool) (n : ℕ) (j : Bool) :=
  Ico (bottom t n j) (topY t n j)
def slab (t : Bool) (n : ℕ) : Region :=
  Ico (leftX t n) (rightX t n) ×ˢ (piece t n false ∪ piece t n true)

theorem slab_mem (x : Plane) (t : Bool) (n : ℕ) :
    x ∈ slab t n ↔ x.1 - n ∈ cut t ∧ x.2 - height t ∈ sectionSet t n := by
  simp only [slab, mem_prod, piece, mem_union, mem_Ico, sectionSet, cut, leftX, rightX,
    bottom, topY, Bool.false_eq_true, if_true, if_false]
  cases t <;> simp only [Bool.false_eq_true, if_true, if_false, mem_Ico] <;>
    simp only [le_sub_iff_add_le, sub_lt_iff_lt_add, add_assoc, add_comm]

def stripFamily (t : Bool) : Region := ⋃ n ∈ (cols t).toFinset, slab t n

theorem star_eq : starTile = stripFamily false ∪ stripFamily true := by
  ext x
  simp only [starTile, mem_setOf_eq, stripFamily, mem_union, mem_iUnion, List.mem_toFinset,
    slab_mem, Bool.exists_bool, exists_prop]

theorem slab_meas (t : Bool) (n : ℕ) : MeasurableSet (slab t n) :=
  measurableSet_Ico.prod (measurableSet_Ico.union measurableSet_Ico)

theorem piece_disj (t : Bool) (n : ℕ) (hn : n ≤ N) :
    Disjoint (piece t n false) (piece t n true) := by
  have hD := D_pos
  have hu := (offset_range n hn).2
  apply disjoint_left.mpr
  intro y hy hy'
  simp only [piece, mem_Ico, bottom, topY, Bool.false_eq_true, if_false, if_true] at hy hy'
  rcases lt_or_gt_of_ne (distinct_cells t n) with h | h
  · have c : (cell' t n : ℝ) + 1 ≤ cell t n := by exact_mod_cast h
    have s := div_le_div_of_nonneg_right c hD.le
    rw [add_div] at s
    linarith
  · have c : (cell t n : ℝ) + 1 ≤ cell' t n := by exact_mod_cast h
    have s := div_le_div_of_nonneg_right c hD.le
    linarith

theorem slab_unique {x : Plane} {t u : Bool} {n m : ℕ}
    (a : x ∈ slab t n) (b : x ∈ slab u m) : n = m ∧ t = u := by
  have hx := ((slab_mem x t n).mp a).1
  have hy := ((slab_mem x u m).mp b).1
  have ha := alpha_range
  have bound : ∀ k : ℕ, ∀ s, x.1 - k ∈ cut s → (k:ℝ) ≤ x.1 ∧ x.1 < (k:ℝ) + 1 := by
    intro k s hs
    cases s <;> simp [cut] at hs <;> constructor <;> linarith
  have hn := bound _ _ hx
  have hm := bound _ _ hy
  have he : n = m := by
    rcases lt_trichotomy n m with h | h | h
    · have : (n:ℝ) + 1 ≤ m := by exact_mod_cast h
      linarith
    · exact h
    · have : (m:ℝ) + 1 ≤ n := by exact_mod_cast h
      linarith
  subst m
  refine ⟨rfl, ?_⟩
  cases t <;> cases u <;> first | rfl | (simp [cut] at hx hy; linarith)

theorem vertical_length (t : Bool) (n : ℕ) (hn : n ≤ N) :
    volume (piece t n false ∪ piece t n true) = ENNReal.ofReal (1/(D:ℝ)) := by
  have h := offset_range n hn
  rw [measure_union (piece_disj t n hn) measurableSet_Ico]
  simp only [piece, Real.volume_Ico, bottom, topY, Bool.false_eq_true, if_false, if_true, add_div]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  ring

theorem slab_volume (t : Bool) (n : ℕ) (hn : n ≤ N) :
    volume (slab t n) =
      ENNReal.ofReal ((if t then 1 - alpha else alpha) * (1/(D:ℝ))) := by
  have h := alpha_range
  rw [slab, Measure.volume_eq_prod, Measure.prod_prod, vertical_length t n hn, Real.volume_Ico,
    ← ENNReal.ofReal_mul (by cases t <;> simp [leftX,rightX] <;> linarith)]
  cases t <;> simp [leftX,rightX]

end PlanarTiling
