import PlanarTiling.ComplexSeparation
import PlanarTiling.MovingOffsets

/-! A finite-valued quasi-periodic function with a nontrivial translation
relation at irrationally separated offsets is constant almost everywhere.
This argument uses no zero-set theorem for recurrence sequences. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory
open scoped Pointwise
variable {I : Type} [Fintype I] {K : Type} [Field K]
variable {R : Subalgebra ℤ ℂ} {F : ℝ → ℂ} {b : I → ℝ} {a : I → ℂ}
    {h : ℝ} {z c : ℂ} {i : I}
open Cycle
open Metric

theorem shifted_ball {r x y : ℝ} (hx : x ∈ ball (0:ℝ) r) (hy : |y| ≤ h) :
    x+y ∈ ball (0:ℝ) (r+h) := by
  rw [mem_ball,Real.dist_eq,sub_zero] at hx ⊢
  exact (abs_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hx hy)

theorem mode_on_ball (hh : 0 < h) (hf : Mode F h z) (hz : z ≠ 0)
    (hp : Palette F) (hm : Measurable F) (hn : a i ≠ 0) (ha : Apart b h)
    (he : ∀ᵐ x ∂volume, ∑ j, a j * F (x+b j) = c) (r : ℝ) (hr : 0 < r) :
    ∃ d : ℂ, ∀ᵐ x ∂volume, x ∈ ball (0:ℝ) r → F x = d := by
  obtain ⟨p,v,d,pr,hv,hs⟩ := common_relation hh hf hz hp hn he
    (isBounded_ball (x := (0:ℝ)) (r := r+h))
  obtain ⟨L,hL,hl,hi⟩ := offset_limits hh ha pr
  let S := ball (0:ℝ) (r+h+h)
  let A := S.indicator F
  let G := fun j x => A (x+L j) * v j
  have hmA : Measurable A := hm.indicator isOpen_ball.measurableSet
  have hmG (j : I) : Measurable (G j) :=
    (hmA.comp (measurable_id.add_const _)).mul_const _
  let U := insert 0 (F '' S)
  have hu : U.Finite := (hp S isBounded_ball).insert _
  have huA (x : ℝ) : A x ∈ U := by
    by_cases hx : x ∈ S
    · rw [show A x = F x from indicator_of_mem hx _]
      exact mem_insert_of_mem _ (mem_image_of_mem _ hx)
    rw [show A x = 0 from indicator_of_notMem hx _]
    exact mem_insert _ _
  have ht : ∀ᶠ k in (tailU : Filter ℕ), ∀ᵐ x ∂volume, x ∈ ball (0:ℝ) (r+h) →
      ∑ j, G j (x+(slide h p k b j - L j)) = d := by
    filter_upwards [hs] with k hk
    filter_upwards [hk] with x hx hx'
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hx hx')
    have hh' : slide h p k b j ∈ Ico 0 h := wrap_in hh _
    have hy : x + slide h p k b j ∈ S := shifted_ball hx' ((abs_of_nonneg hh'.1).trans_le hh'.2.le)
    simp only [G,A,← add_sub_assoc,sub_add_cancel,indicator_of_mem hy]
  obtain ⟨D,hD⟩ := separate_complex (t := fun k j => slide h p k b j - L j)
    (add_pos hr hh) hmG (hu.mul (finite_range v))
    (fun j x => mul_mem_mul (huA _) (mem_range_self j)) hl hi ht i
  refine ⟨D/v i,?_⟩
  filter_upwards [(measurePreserving_sub_right volume (L i)).quasiMeasurePreserving.ae hD]
    with x hx hx'
  have hy := shifted_ball (h := h) hx' (y := -L i) (by rw [abs_neg,abs_of_nonneg (hL i).1]; exact (hL i).2)
  rw [← sub_eq_add_neg] at hy
  have hxS : x ∈ S := ball_subset_ball (by linarith : r ≤ r+h+h) hx'
  apply (eq_div_iff hv).mpr
  simpa only [G,A,sub_add_cancel,indicator_of_mem hxS] using hx hy

theorem mode_rigidity (hh : 0 < h) (hf : Mode F h z) (hz : z ≠ 0)
    (hp : Palette F) (hm : Measurable F) (hn : a i ≠ 0) (ha : Apart b h)
    (he : ∀ᵐ x ∂volume, ∑ j, a j * F (x+b j) = c) :
    ∃ d : ℂ, ∀ᵐ x ∂volume, F x = d := by
  choose d hd using fun n : ℕ =>
    mode_on_ball hh hf hz hp hm hn ha he ((n:ℝ)+1) (by positivity)
  have he' := ae_all_iff.mpr hd
  obtain ⟨x,hx⟩ := he'.exists
  refine ⟨F x,?_⟩
  filter_upwards [he'] with y hy
  obtain ⟨n,hn'⟩ := exists_nat_gt (max (dist x 0) (dist y 0))
  have ht := lt_add_of_lt_of_nonneg hn' zero_le_one
  exact (hy n ((le_max_right _ _).trans_lt ht)).trans
    (hx n ((le_max_left _ _).trans_lt ht)).symm

end PlanarTiling.Frequency
