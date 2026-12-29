import PlanarTiling.WindowMean

/-! A finite family of vertical sections tiled with signed real
weights. Every test on one unit interval uses finitely many terms. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
open Project Shift
variable {A Ω : Region} {F H : Weight} {M : Config} {p : Plane} {S : Set ℝ}
variable {I : Type*} {U V W : Set ℝ}

theorem sample_identity (s : Finset I) (U : I → Set ℝ) (u : I → ℝ → ℝ)
    (hm : ∀ i ∈ s, MeasurableSet (U i)) (hb : ∀ i ∈ s, Bornology.IsBounded (U i))
    (ht : ∀ i ∈ s, Tame (u i))
    (he : ∀ᵐ y ∂volume, ∑ i ∈ s, LinearWindow.sum (light (U i)) (u i) y = c)
    (n : ℤ) : ∑ i ∈ s, sample (U i) (u i) n = c := by
  classical
  let W := unitWindow n
  have hw : Bornology.IsBounded W := isCompact_Icc.isBounded.subset Ico_subset_Icc_self
  let B := fun i => support (u i) ∩ (W-U i)
  have hf : (⋃ i ∈ (↑s : Set I), B i).Finite := s.finite_toSet.biUnion
    fun i hi => (ht i hi).1 _ (hw.sub (hb i hi))
  let t := hf.toFinset
  have hin (i) (hi : i ∈ s) {z y} (hz : u i z ≠ 0) (hy : y ∈ W)
      (hu : y-z ∈ U i) : z ∈ t :=
    hf.mem_toFinset.mpr (mem_biUnion hi (show z ∈ B i from
      ⟨hz,y,hy,y-z,hu,sub_sub_cancel _ _⟩))
  let V := fun q : I × ℝ => pushed (U q.1) q.2
  let v := fun q : I × ℝ => u q.1 q.2
  have h₁ : ∀ᵐ y ∂volume, y ∈ W → ∑ q ∈ s ×ˢ t, v q * light (V q) y = c := by
    filter_upwards [he] with y hy hy'
    rw [Finset.sum_product,← hy]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hl (z : ℝ) : light (V (i,z)) y = light (U i) (y-z) := by
      by_cases hu : y-z ∈ U i
      · exact (light_on (show y ∈ V (i,z) from hu)).trans (light_on hu).symm
      exact (light_off (show y ∉ V (i,z) from hu)).trans (light_off hu).symm
    simp only [v,hl]
    symm
    apply finsum_eq_sum_of_support_subset
    intro z hz
    exact hin i hi (left_ne_zero_of_mul hz) hy' (by_contra fun hn =>
      right_ne_zero_of_mul hz (light_off hn))
  have h₂ := weighted_length (W := W) (s ×ˢ t) V v
    (fun q hq => pushed_meas (hm _ (Finset.mem_product.mp hq).1) _)
    measurableSet_Ico hw h₁
  have h₃ : volume.real W = 1 := by simp [W,unitWindow,Real.volume_real_Ico]
  rw [h₃,mul_one,Finset.sum_product] at h₂
  rw [← h₂]
  refine Finset.sum_congr rfl fun i hi => ?_
  apply finsum_eq_sum_of_support_subset
  intro z hz
  have hn : (W ∩ pushed (U i) z).Nonempty := by
    by_contra h
    apply right_ne_zero_of_mul hz
    change volume.real (W ∩ pushed (U i) z) = 0
    rw [not_nonempty_iff_eq_empty.mp h,measureReal_def,measure_empty,ENNReal.toReal_zero]
  obtain ⟨y,hy,hz'⟩ := hn
  exact hin i hi (left_ne_zero_of_mul hz) hy hz'

theorem section_rates (s : Finset I) (U : I → Set ℝ) (u : I → ℝ → ℝ)
    (hm : ∀ i ∈ s, MeasurableSet (U i)) (hb : ∀ i ∈ s, Bornology.IsBounded (U i))
    (ht : ∀ i ∈ s, Tame (u i))
    (he : ∀ᵐ y ∂volume, ∑ i ∈ s, LinearWindow.sum (light (U i)) (u i) y = c) :
    ∑ i ∈ s, density (u i) * volume.real (U i) = c := by
  have h := mean_sum s (u := fun i => sample (U i) (u i))
    (fun i hi => sample_bdd (hm i hi) (hb i hi) (ht i hi))
  rw [funext (sample_identity s U u hm hb ht he),mean_const] at h
  exact (Finset.sum_congr rfl (fun i hi => (sample_mean (hm i hi) (hb i hi) (ht i hi)).symm)).trans
    h.symm

end PlanarTiling.LineMass
