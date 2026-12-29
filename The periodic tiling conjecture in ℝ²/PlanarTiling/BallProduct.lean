import PlanarTiling.BallDifference
import PlanarTiling.Relations

/-! Telescope all factors, charging the window only for the sum of
the lengths of the final integer multiples. -/
noncomputable section
namespace PlanarTiling.Shift
open Set MeasureTheory Filter Metric
variable {G I : Type*} [NormedAddCommGroup G] [MeasurableSpace G]
    {μ : Measure G} {p : G} {r R : ℝ} {f : G → ℤ} {s : Finset I} {v : I → G}

omit [MeasurableSpace G] in
theorem apply_insert [DecidableEq I] {i : I} (hi : i ∉ s) (v : I → G) (f : G → ℤ) :
    act (differences (insert i s) v) f = act (delta (v i)) (act (differences s v) f) := by
  rw [act_product,differences,Finset.prod_insert hi,differences]

omit [MeasurableSpace G] in
theorem apply_insert' [DecidableEq I] {i : I} (hi : i ∉ s) (v : I → G) (f : G → ℤ) :
    act (differences (insert i s) v) f = act (differences s v) (act (delta (v i)) f) := by
  rw [act_product,mul_comm,← act_product,apply_insert hi]

variable [NormedSpace ℝ G]

theorem ZeroBall.telescope (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ)
    (h : ZeroBall μ p R (act (differences s v) f)) (m : I → ℤ)
    (hr : r + ∑ i ∈ s, ‖m i • v i‖ ≤ R) :
    ZeroBall μ p r (act (differences s (fun i => m i • v i)) f) := by
  classical
  induction s using Finset.induction_on generalizing r f with
  | empty =>
    simpa only [differences,Finset.prod_empty] using
      h.mono (show r ≤ R by simpa only [Finset.sum_empty,add_zero] using hr)
  | insert i s hi ih =>
    rw [apply_insert' hi] at h
    rw [Finset.sum_insert hi,← add_assoc] at hr
    have hh := ih h hr
    rw [act_product,mul_comm,← act_product] at hh
    rw [apply_insert hi]
    exact hh.multiple tr le_rfl

end PlanarTiling.Shift
