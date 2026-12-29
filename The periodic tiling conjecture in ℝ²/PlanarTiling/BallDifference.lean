import PlanarTiling.Differences
import PlanarTiling.Local

/-! An integer multiple of one difference is legitimate after
shrinking the window by the total length of the walk. -/
noncomputable section
namespace PlanarTiling.Shift
open Set MeasureTheory Filter Metric
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G]
    {μ : Measure G} {p v : G} {r R : ℝ} {f : G → ℤ}

def ZeroBall (μ : Measure G) (p : G) (R : ℝ) (f : G → ℤ) : Prop :=
  ∀ᵐ x ∂μ, x ∈ ball p R → f x = 0

omit [NormedSpace ℝ G] in
theorem ZeroBall.mono (h : ZeroBall μ p R f) (hr : r ≤ R) : ZeroBall μ p r f := by
  filter_upwards [h] with x hx hy
  exact hx (ball_subset_ball hr hy)

omit [NormedSpace ℝ G] [MeasurableSpace G] in
theorem walk_dist (x p z : G) : dist (x+z) p ≤ dist x p + ‖z‖ := by
  rw [add_comm (dist x p),← show dist (x+z) x = ‖z‖ by simp [dist_eq_norm]]
  exact dist_triangle _ _ _

theorem ZeroBall.walk (h : ZeroBall μ p R (act (delta v) f))
    (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ) (m : ℤ) :
    ∀ᵐ x ∂μ, dist x p + ‖m • v‖ < R → f x = f (x+m • v) := by
  have he (z : G) : ∀ᵐ x ∂μ, dist x p + ‖z‖ < R → f (x+z) = f (x+z+v) := by
    filter_upwards [(tr (-z)).quasiMeasurePreserving.ae h] with x hx hz
    rw [sub_neg_eq_add] at hx
    have hg := hx (mem_ball.mpr ((walk_dist _ _ _).trans_lt hz))
    rwa [delta_apply,sub_eq_zero] at hg
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have hs : ‖(i:ℤ) • v‖ ≤ ‖((i:ℤ)+1) • v‖ := by
      simp only [norm_zsmul ℝ,Int.cast_natCast,Int.cast_add,Int.cast_one,Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ (i:ℝ) by positivity),abs_of_pos (by positivity : 0 < (i:ℝ)+1)]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    filter_upwards [ih,he ((i:ℤ) • v)] with x hx hz ha
    have hb := (add_le_add_left hs (dist x p)).trans_lt ha
    rw [add_smul,one_smul,← add_assoc]
    exact (hx hb).trans (hz hb)
  | pred i ih =>
    have hs : ‖(-(i:ℤ)) • v‖ ≤ ‖(-(i:ℤ)-1) • v‖ := by
      rw [show -(i:ℤ)-1 = -((i:ℤ)+1) by omega,neg_smul,neg_smul,norm_neg,norm_neg]
      simp only [norm_zsmul ℝ,Int.cast_natCast,Int.cast_add,Int.cast_one,Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ (i:ℝ) by positivity),abs_of_pos (by positivity : 0 < (i:ℝ)+1)]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    filter_upwards [ih,he ((-(i:ℤ)-1) • v)] with x hx hz ha
    have hb := (add_le_add_left hs (dist x p)).trans_lt ha
    have hc := hz ha
    rw [add_assoc,sub_smul,one_smul,sub_add_cancel] at hc
    rw [sub_smul,one_smul]
    exact (hx hb).trans hc.symm

theorem ZeroBall.multiple (h : ZeroBall μ p R (act (delta v) f))
    (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ)
    {m : ℤ} (hr : r + ‖m • v‖ ≤ R) :
    ZeroBall μ p r (act (delta (m • v)) f) := by
  filter_upwards [h.walk tr m] with x hx hy
  rw [delta_apply,sub_eq_zero]
  exact hx ((add_lt_add_right (mem_ball.mp hy) _).trans_le hr)

end PlanarTiling.Shift
