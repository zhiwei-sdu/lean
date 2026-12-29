import PlanarTiling.LineDifferences

/-! Nonzero periods up to commensurability. Boundedness removes
the repeated factor after passing to a common period. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
variable {J L : Finset ℝ} {Y : Type*} {g : Y → ℝ → ℝ}

def Related (a b : ℝ) := ∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ i*a = j*b

theorem related_refl (a : ℝ) : Related a a := ⟨1,1,one_ne_zero,one_ne_zero,rfl⟩

theorem Related.symm (h : Related a b) : Related b a := by
  obtain ⟨i,j,hi,hj,he⟩ := h
  exact ⟨j,i,hj,hi,he.symm⟩

theorem Related.trans (h : Related a b) (g : Related b c) : Related a c := by
  obtain ⟨i,j,hi,hj,he⟩ := h
  obtain ⟨k,l,hk,hl,he'⟩ := g
  refine ⟨k*i,j*l,mul_ne_zero hk hi,mul_ne_zero hj hl,?_⟩
  rw [Int.cast_mul,Int.cast_mul,mul_assoc,he,mul_left_comm,mul_assoc,he']

theorem Related.common (h : Related a b) (ha : a ≠ 0) :
    ∃ t, 0 < t ∧ (∃ m : ℤ, (m:ℝ)*a = t) ∧ (∃ n : ℤ, (n:ℝ)*b = t) := by
  obtain ⟨i,j,hi,_,he⟩ := h
  have hn := mul_ne_zero (Int.cast_ne_zero.mpr hi : (i:ℝ) ≠ 0) ha
  rcases lt_or_gt_of_ne hn with h'|h'
  · exact ⟨_,neg_pos.mpr h',⟨-i,by rw [Int.cast_neg,neg_mul]⟩,
      ⟨-j,by rw [Int.cast_neg,neg_mul,he]⟩⟩
  exact ⟨_,h',⟨i,rfl⟩,⟨j,he.symm⟩⟩

theorem related_multiple (ht : 0 < t) {m : ℤ} (he : m*a = t) : Related a t :=
  ⟨m,1,fun h => ht.ne' (by rw [← he,h,Int.cast_zero,zero_mul]),one_ne_zero,
    by rw [Int.cast_one,one_mul,he]⟩

theorem square_jump (hw : Bdd w) (h : jump a (jump a w) = 0) : jump a w = 0 := by
  have hp := jump_period.mp h
  funext z
  let v := fun n : ℤ => w (z+n*a)
  have hb : Bdd v := hw.comp _
  have he (n : ℤ) : v n - v (n+1) = jump a w z := by
    rw [← hp.int_mul n z]
    simp only [v,jump,Int.cast_add,Int.cast_one,add_mul,one_mul,← add_assoc]
  have hh := mean_sub hb (hb.comp (fun n => n+1))
  rw [funext he,mean_const,mean_step hb,sub_self] at hh
  exact hh

theorem common_jump (hw : Bdd w) (h : jump a (jump b w) = 0)
    (h₁ : ∃ m : ℤ, (m:ℝ)*a = t) (h₂ : ∃ n : ℤ, (n:ℝ)*b = t) :
    jump t w = 0 := by
  obtain ⟨m,hm⟩ := h₁
  obtain ⟨n,hn⟩ := h₂
  have hp : jump t (jump b w) = 0 :=
    jump_period.mpr (hm ▸ (jump_period.mp h).int_mul m)
  rw [jump_comm] at hp
  exact square_jump hw (jump_period.mpr (hn ▸ (jump_period.mp hp).int_mul n))

end PlanarTiling.LineMass
