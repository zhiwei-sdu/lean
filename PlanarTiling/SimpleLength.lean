import PlanarTiling.BoundedRates

/-! Finite linear combinations of indicators on a bounded test
set. Restricting the equation to the two sides of an indicator
gives the integration identity for arbitrary real coefficients. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
open Project Shift
variable {A Ω : Region} {F H : Weight} {M : Config} {p : Plane} {S : Set ℝ}
variable {I : Type*} {U V W : Set ℝ}

theorem split_length (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hb : Bornology.IsBounded V) :
    volume.real (V ∩ U) + volume.real (V \ U) = volume.real V := by
  have hs : V ∩ U ⊆ V := inter_subset_left
  have he : V \ U = V \ (V ∩ U) := by ext; simp
  rw [he,measureReal_def,measureReal_def,measureReal_def,
    measure_diff hs (hV.inter hU).nullMeasurableSet (hb.subset hs).measure_lt_top.ne,
    ENNReal.toReal_sub_of_le (measure_mono hs) hb.measure_lt_top.ne]
  ring

theorem weighted_length (s : Finset I) (U : I → Set ℝ) (u : I → ℝ)
    (hm : ∀ i ∈ s, MeasurableSet (U i)) (hW : MeasurableSet W)
    (hb : Bornology.IsBounded W)
    (he : ∀ᵐ y ∂volume, y ∈ W → ∑ i ∈ s, u i * light (U i) y = c) :
    ∑ i ∈ s, u i * volume.real (W ∩ U i) = c * volume.real W := by
  classical
  induction s using Finset.induction_on generalizing W c with
  | empty =>
    rw [Finset.sum_empty]
    by_cases hz : volume W = 0
    · rw [measureReal_def,hz,ENNReal.toReal_zero,mul_zero]
    obtain ⟨y,hy,h⟩ := ((frequently_ae_iff.mpr hz).and_eventually he).exists
    have hx := h hy
    rw [Finset.sum_empty] at hx
    rw [← hx,zero_mul]
  | @insert i s hi ih =>
    have hu := hm i (Finset.mem_insert_self _ _)
    have hm' := fun j hj => hm j (Finset.mem_insert_of_mem (s := s) hj)
    have h₁ := ih (c := c-u i) hm' (hW.inter hu) (hb.subset inter_subset_left) (by
      filter_upwards [he] with y hy h
      have h' := hy h.1
      rw [Finset.sum_insert hi,light_on h.2,mul_one] at h'
      exact eq_sub_of_add_eq' h')
    have h₂ := ih (c := c) hm' (hW.diff hu) (hb.subset diff_subset) (by
      filter_upwards [he] with y hy h
      have h' := hy h.1
      rwa [Finset.sum_insert hi,light_off h.2,mul_zero,zero_add] at h')
    have h₃ (j) (hj : j ∈ s) : u j * volume.real (W ∩ U j) =
        u j * volume.real ((W ∩ U i) ∩ U j) + u j * volume.real ((W \ U i) ∩ U j) := by
      have hh := split_length hu (hW.inter (hm' j hj)) (hb.subset inter_subset_left)
      rw [← mul_add,inter_right_comm W (U i),
        show (W \ U i) ∩ U j = (W ∩ U j) \ U i by ext; simp; tauto,hh]
    rw [Finset.sum_insert hi,Finset.sum_congr rfl h₃,Finset.sum_add_distrib,h₁,h₂]
    rw [← split_length hu hW hb]
    ring

end PlanarTiling.LineMass
