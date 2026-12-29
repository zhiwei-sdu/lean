import PlanarTiling.FiniteDensities

/-! The sum of the positive steps is a uniform observation length.
If the row vanishes there, remove one factor and one interval
length, then use the recovered period. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
variable {J L : Finset ℝ} {Y : Type*} {g : Y → ℝ → ℝ}

theorem detect_zero (hJ : Reduced J) (hk : steps J w = 0)
    (he : ∀ x ∈ Icc 0 (∑ a ∈ J, a), w x = 0) : w = 0 := by
  induction J using Finset.induction_on generalizing w with
  | empty => rwa [steps_empty] at hk
  | @insert a s ha ih =>
    have hp := hJ.1 a (Finset.mem_insert_self _ _)
    have h' := hJ.mono (Finset.subset_insert a s)
    rw [steps_insert ha,← steps_comm] at hk
    rw [Finset.sum_insert ha] at he
    have hz : jump a w = 0 := by
      refine ih h' hk ?_
      intro x hx
      rw [mem_Icc] at hx
      rw [jump,he x (by rw [mem_Icc]; constructor <;> linarith),
        he (x+a) (by rw [mem_Icc]; constructor <;> linarith),sub_self]
    funext x
    obtain ⟨n,hn,_⟩ := Strip.offset_unique hp x
    rw [← (jump_period.mp hz).int_mul n x]
    have hb : 0 ≤ ∑ i ∈ s, i := Finset.sum_nonneg fun i hi => (h'.1 i hi).le
    exact he _ ⟨hn.1,(hn.2.le.trans (le_add_of_nonneg_right hb))⟩

theorem detection_interval (h : Soluble g) :
    ∃ R : ℝ, ∀ y, g y ≠ 0 → ∃ z ∈ Icc 0 R, g y z ≠ 0 := by
  obtain ⟨J,hJ,hk⟩ := h
  refine ⟨∑ a ∈ J, a,fun y hy => ?_⟩
  by_contra! hn
  exact hy (detect_zero hJ (hk y) hn)

end PlanarTiling.LineMass
