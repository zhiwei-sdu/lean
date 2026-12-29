import PlanarTiling.TestOrder
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex

/-! A quadratic remainder for the translation of a test, uniform in
the base point and simultaneously in every derivative up to a fixed order. -/
noncomputable section
namespace PlanarTiling.Distribution
open Set Function Metric Filter Topology
open scoped ContDiff Pointwise
variable {U K H : Region} {v w : Plane} {f g : Plane → ℂ}
variable {T : Dual U} {m : ℕ} {B C : ℝ}

def error (f : Scalar) (w v : Plane) := trans (w+v) f - trans w f - trans w (partialD v f)

theorem Smooth.error_smooth (hf : Smooth f) (w v : Plane) :
    Smooth (error f w v) :=
  ContDiff.sub (ContDiff.sub (hf.translated _) (hf.translated _))
    ((hf.deriv v).translated _)

theorem partial_error (hf : Smooth f) (u w v : Plane) :
    partialD u (error f w v) = error (partialD u f) w v := by
  have hh : Smooth (trans (w+v) f - trans w f) :=
    ContDiff.sub (hf.translated _) (hf.translated _)
  unfold error
  rw [partial_sub hh ((hf.deriv v).translated w),partial_sub (hf.translated _) (hf.translated _),
    partial_trans,partial_trans,partial_trans,partial_comm hf u v]

theorem gradient_lipschitz (hf : Smooth f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ C * ‖y-x‖ := by
  have hg : ContDiff ℝ ∞ (fderiv ℝ f) := ContDiff.fderiv_right hf (by simp)
  obtain ⟨C,hC⟩ := ((hc.fderiv ℝ).fderiv ℝ).exists_bound_of_continuous
    (hg.continuous_fderiv (by simp))
  refine ⟨C,(norm_nonneg _).trans (hC 0),fun x y => ?_⟩
  exact (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (fun a _ => hg.differentiable (by simp) a) (fun a _ => hC a)
    (mem_univ x) (mem_univ y)

theorem error_bound (hf : Smooth f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w v x, ‖error f w v x‖ ≤ C * ‖v‖^2 := by
  obtain ⟨C,hC,h⟩ := gradient_lipschitz hf hc
  refine ⟨C,hC,fun w v x => ?_⟩
  let y := x+w
  have ht : y+v ∈ closedBall y ‖v‖ := by simp
  have hm (a) (ha : a ∈ closedBall y ‖v‖) : ‖fderiv ℝ f a - fderiv ℝ f y‖ ≤ C * ‖v‖ :=
    (h y a).trans (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm] : ‖a-y‖ ≤ ‖v‖) hC)
  have he := (convex_closedBall y ‖v‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun a _ => hf.diff a) hm (mem_closedBall_self (norm_nonneg v)) ht
  rw [add_sub_cancel_left,mul_assoc,← sq] at he
  simpa only [error,Pi.sub_apply,trans,partialD,← add_assoc] using he

theorem error_jet (hk : IsCompact K) (hf : On K f) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w v, Jet m (C * ‖v‖^2) (error f w v) := by
  induction m generalizing f with
  | zero =>
    obtain ⟨C,hC,h⟩ := error_bound hf.1 (HasCompactSupport.of_support_subset_isCompact hk hf.2)
    exact ⟨C,hC,h⟩
  | succ m ih =>
    obtain ⟨C,hC,h⟩ := error_bound hf.1 (HasCompactSupport.of_support_subset_isCompact hk hf.2)
    obtain ⟨A,hA,ha⟩ := ih (hf.deriv hk e₁)
    obtain ⟨B,hB,hb⟩ := ih (hf.deriv hk e₂)
    refine ⟨C+A+B,by positivity,fun w v => ⟨fun x => ?_,?_,?_⟩⟩
    · exact (h w v x).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    · rw [partial_error hf.1]
      exact (ha w v).increase (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    rw [partial_error hf.1]
    exact (hb w v).increase (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

end PlanarTiling.Distribution
