import PlanarTiling.CompactMasks
import PlanarTiling.Area
import PlanarTiling.Rectangles

/-!
# The region in the supplied manuscript, Section 2

These definitions use k = 11025, the shift indexed by the base b,
and the single split at N. The older witness is called starTile.
The present file concerns geometry and measure, not tilability.
-/
noncomputable section
namespace PlanarTiling.CompactMasks
open Set MeasureTheory

def indices (t : Bool) := if t then S₁ else S₀

/-- Recover the base b from the final column number. -/
def baseIndex (n : ℕ) := if n = N then 0 else n - (n % 4)*k

theorem recover_base {b d : ℕ} (hb : b < 4*k) (hm : 4 ∣ b) (hd : d ≤ 2) :
    baseIndex (column b d) = b := by
  have e : (b + d*k)%4 = d := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hm,zero_add,Nat.mod_mod,Nat.mul_mod]
    simp [show k%4 = 1 by decide,Nat.mod_eq_of_lt (show d < 4 by omega)]
  unfold baseIndex column
  split
  · rename_i h
    rw [if_pos rfl,h.1]
  have h : b + d*k ≠ N := by unfold N k at *; omega
  rw [if_neg h,e,Nat.add_sub_cancel]

def digit (t : Bool) (n : ℕ) := if t then n%k else 0
def cellIndex (t : Bool) (n : ℕ) :=
  if (digit t n)%2 = (if n%4 = 0 then 1 else 0) then digit t n else digit t n + k

theorem cell_rule (t : Bool) (n : ℕ) :
    cellIndex t n < D ∧ cellIndex t n % 2 = (if n%4 = 0 then 1 else 0) ∧
      cellIndex t n % k = digit t n := by
  have h : digit t n < k := by
    unfold digit
    split
    · exact Nat.mod_lt _ (by decide)
    exact (by decide)
  have hm := Nat.mod_eq_of_lt h
  have hp : (digit t n + k)%2 = ((digit t n)%2+1)%2 := by
    rw [Nat.add_mod,show k%2 = 1 by decide]
  unfold cellIndex D
  by_cases he : (digit t n)%2 = (if n%4 = 0 then 1 else 0)
  · rw [if_pos he]
    exact ⟨by omega,he,hm⟩
  rw [if_neg he]
  refine ⟨by omega,?_,by rw [Nat.add_mod_right,hm]⟩
  rw [hp]
  split_ifs at * <;> omega

theorem paired_cells {b : ℕ} (hb : 4 ∣ b) (t : Bool) :
    let c := cellIndex t (column b 0)
    let c' := cellIndex t (column b (if t then 2 else 1))
    c + k = c' ∨ c' + k = c := by
  have h0 : b % 4 = 0 := Nat.mod_eq_zero_of_dvd hb
  have h1 : (b+k) % 4 = 1 := by rw [Nat.add_mod,h0,show k%4=1 by decide]
  have h2 : (b+2*k) % 4 = 2 := by rw [Nat.add_mod,h0,show (2*k)%4=2 by decide]
  have aux (a : ℕ) (h : a % 4 ≠ 0) (he : a%k = b%k) (u : Bool) :
      cellIndex u b + k = cellIndex u a ∨ cellIndex u a + k = cellIndex u b := by
    simp only [cellIndex,digit,h0,h,he,if_true,if_false]
    generalize (if u then b%k else 0) = z
    split_ifs <;> omega
  cases t
  · simp only [Bool.false_eq_true,if_false,column,OfNat.zero_ne_ofNat,
      OfNat.one_ne_ofNat,and_false,zero_mul,add_zero,one_mul]
    exact aux (b+k) (by omega) (Nat.add_mod_right _ _) false
  by_cases he : b = 0
  · subst b
    decide
  simp only [if_true,column,he,false_and,if_false,zero_mul,add_zero]
  exact aux (b+2*k) (by omega) (by rw [Nat.add_mod,Nat.mul_mod_left,add_zero,Nat.mod_mod]) true

def shift (n : ℕ) : ℝ := alpha / (4 * (k:ℝ) * D) * baseIndex n
def lo (t : Bool) (n : ℕ) : ℝ :=
  if n = N then alpha / D else (cellIndex t n : ℝ) / D + shift n
def hi (t : Bool) (n : ℕ) : ℝ :=
  if n = N then 1 / (D:ℝ) else ((cellIndex t n : ℝ)+1) / D + shift n
def cutLo : ℝ := ((k:ℝ)+1)/D
def cutHi : ℝ := ((k:ℝ)+1+alpha)/D
def vertical (t : Bool) (n : ℕ) : Set ℝ :=
  Ico (lo t n) (hi t n) ∪ (if n = N then Ico cutLo cutHi else ∅)
def slab (t : Bool) (n : ℕ) : Region :=
  Ico (leftX t n) (rightX t n) ×ˢ vertical t n
def stripFamily (t : Bool) : Region := ⋃ n ∈ (indices t).toFinset, slab t n
def paperTile : Region := stripFamily false ∪ stripFamily true

theorem slab_meas (t : Bool) (n : ℕ) : MeasurableSet (slab t n) := by
  refine measurableSet_Ico.prod (measurableSet_Ico.union ?_)
  split
  · exact measurableSet_Ico
  exact MeasurableSet.empty

theorem slab_unique {x : Plane} {t u : Bool} {n m : ℕ}
    (a : x ∈ slab t n) (b : x ∈ slab u m) : n = m ∧ t = u := by
  have hx := a.1
  have hy := b.1
  have ha := alpha_range
  have bound : ∀ i : ℕ, ∀ s, x.1 ∈ Ico (leftX s i) (rightX s i) →
      (i:ℝ) ≤ x.1 ∧ x.1 < (i:ℝ) + 1 := by
    intro i s h
    cases s <;> simp [leftX,rightX] at h <;> constructor <;> linarith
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
  cases t <;> cases u <;> first | rfl | (simp [leftX,rightX] at hx hy; linarith)

theorem positive_D : 0 < (D:ℝ) := by norm_num [D,k]

theorem vertical_length (t : Bool) (n : ℕ) :
    volume (vertical t n) = ENNReal.ofReal (1/(D:ℝ)) := by
  have ha := alpha_range
  have hd := positive_D
  by_cases hn : n = N
  · subst n
    have dis : Disjoint (Ico (alpha / D) (1/(D:ℝ))) (Ico cutLo cutHi) := by
      apply disjoint_left.mpr
      intro y h₁ h₂
      exact h₁.2.not_ge (le_trans (div_le_div_of_nonneg_right
        (le_add_of_nonneg_left (Nat.cast_nonneg k)) hd.le) h₂.1)
    simp only [vertical,lo,hi,if_true]
    rw [measure_union dis measurableSet_Ico]
    simp only [Real.volume_Ico,cutLo,cutHi,add_div]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (div_le_div_of_nonneg_right ha.2.le hd.le))
      (by linarith [div_pos ha.1 hd])]
    congr 1
    ring
  simp only [vertical,lo,hi,if_neg hn,union_empty,Real.volume_Ico]
  congr 1
  ring

theorem slab_volume (t : Bool) (n : ℕ) :
    volume (slab t n) =
      ENNReal.ofReal ((if t then 1 - alpha else alpha) * (1/(D:ℝ))) := by
  have h := alpha_range
  rw [slab, Measure.volume_eq_prod, Measure.prod_prod, vertical_length, Real.volume_Ico,
    ← ENNReal.ofReal_mul (by cases t <;> simp [leftX,rightX] <;> linarith)]
  cases t <;> simp [leftX,rightX]

end PlanarTiling.CompactMasks
