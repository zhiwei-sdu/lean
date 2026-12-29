import PlanarTiling.CompactLabels

/-!
# A single extremal pair in the last column

After restriction to the irrational cut only one side remains.
The sign of the slope determines which two corners survive.
-/
noncomputable section
namespace PlanarTiling.CompactMasks
open Corner (GR Tor proj atom phase phase_atom)
variable {u v : Plane} {g : Tor u v →+ ℝ} {r : ℝ}

def target (r : ℝ) := r * ((N:ℝ)+alpha) + (if 0 ≤ r then (4:ℝ)*k else 0)

def lastLane : Lane := ⟨true,⟨N,List.mem_toFinset.mpr edge_indices.2.2.1⟩⟩

theorem before_last (l : Lane) (h : l ≠ lastLane) : l.2.val < N := by
  refine lt_of_le_of_ne (Col.le l.2) ?_
  rintro he
  rcases l with ⟨b,n⟩
  cases b
  · exact edge_indices.2.2.2 (he ▸ (show n.val ∈ S₀ from List.mem_toFinset.mp n.property))
  apply h
  have hn : n = lastLane.2 := Subtype.ext he
  rw [hn]
  rfl

theorem misses_target {b : Bool} (n : Col b) (hn : n.val < N) (r : ℝ) :
    r * ((n.val:ℝ)+alpha) + baseIndex n ≠ target r := by
  have hs : (baseIndex n:ℝ) < 4*k := by exact_mod_cast (col_data n).2
  have h : (n.val:ℝ) + alpha < N + alpha := by
    exact add_lt_add_right (by exact_mod_cast hn : (n.val:ℝ) < N) _
  unfold target
  split
  · rename_i he
    exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le he) hs).ne
  rename_i he
  exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_neg_left h (lt_of_not_ge he))
    (Nat.cast_nonneg _)).ne'

def ReadLabel (g : Tor u v →+ ℝ) (r : ℝ) : Prop :=
  ∀ (x : ℝ) (n : ℕ) (q : ℤ),
    g (proj u v (x,(q:ℝ)/D + betaCut*n)) = r*x + n

theorem ReadLabel.natural (hg : ReadLabel g r) (x : ℝ) (n q : ℕ) :
    g (proj u v (x,(q:ℝ)/D + betaCut*n)) = r*x + n := by
  simpa only [Int.cast_natCast] using hg x n q

theorem ReadLabel.discard (hg : ReadLabel g r) (l : Lane) (hl : l ≠ lastLane) :
    phase g (target r) (cutSum u v l) = 0 := by
  have hn := before_last l hl
  obtain ⟨b,n⟩ := l
  have h := misses_target n hn r
  have ne : n.val ≠ N := hn.ne
  have low := hg.natural ((n.val:ℝ)+alpha) (baseIndex n) (cellIndex b n)
  have high := hg.natural ((n.val:ℝ)+alpha) (baseIndex n) (cellIndex b n+1)
  rw [Nat.cast_add,Nat.cast_one] at high
  cases b <;> simp only [cutSum,pair,bottom,topY,lo,hi,ne,if_true,if_false,
    Bool.false_eq_true,sub_self,add_zero,cutAtom,map_sub,phase_atom,
    show shift n = betaCut * baseIndex n from rfl,low,high,if_neg h]

def leftMark (r : ℝ) := if 0 ≤ r then alpha/D else cutLo
def rightMark (r : ℝ) := if 0 ≤ r then cutHi else 1/(D:ℝ)

theorem ReadLabel.last (hg : ReadLabel g r) :
    phase g (target r) (cutSum u v lastLane) =
      cutAtom u v N (leftMark r) - cutAtom u v N (rightMark r) := by
  let x := (N:ℝ)+alpha
  have low : g (proj u v (x,alpha/D)) = r*x + (4:ℝ)*k := by
    simpa only [Nat.cast_zero,zero_div,zero_add,Nat.cast_mul,Nat.cast_ofNat,
      scale_cut] using hg.natural x (4*k) 0
  have high : g (proj u v (x,cutHi)) = r*x + (4:ℝ)*k := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,scale_cut,
      cutHi,add_div] using hg.natural x (4*k) (k+1)
  have mid : g (proj u v (x,1/(D:ℝ))) = r*x := by
    simpa only [Nat.cast_zero,Nat.cast_one,mul_zero,add_zero] using hg.natural x 0 1
  have mid' : g (proj u v (x,cutLo)) = r*x := by
    simpa only [Nat.cast_zero,Nat.cast_add,Nat.cast_one,mul_zero,add_zero,cutLo]
      using hg.natural x 0 (k+1)
  have hp : 0 < (4:ℝ)*k := by norm_num [k]
  have hn : r*x ≠ r*x + (4:ℝ)*k := by linarith
  simp only [cutSum,lastLane,pair,topY,bottom,lo,hi,if_true,Bool.false_eq_true,if_false,
    map_add,map_sub,cutAtom,phase_atom]
  unfold target leftMark rightMark
  dsimp only [x] at low high mid mid' hn
  simp only [low,high,mid,mid']
  by_cases h : 0 ≤ r <;> simp only [h,if_true,if_false,add_zero,if_neg hn,if_neg hn.symm] <;> abel

end PlanarTiling.CompactMasks
