import PlanarTiling.LabelMoments

/-! Uniform polynomial approximation on the bounded range of the label. -/
noncomputable section
namespace PlanarTiling.Carrier
open Set MeasureTheory Measure Function Filter Topology
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable {μ ν η : Measure G} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure η]
variable {d : C(G,ℝ)}

omit [AddCommGroup G] [IsTopologicalAddGroup G] [T2Space G] [SecondCountableTopology G] in
theorem weighted_dist (g : C(G,ℝ)) (w w' : ℝ → ℝ) (hw : Continuous w)
    (hw' : Continuous w') {ε : ℝ} (he : ∀ y, |w (d y) - w' (d y)| < ε) :
    dist (∫ y, w (d y) * g y ∂ν) (∫ y, w' (d y) * g y ∂ν) ≤ ε * ‖g‖ * ν.real univ := by
  rw [dist_eq_norm,← integral_sub (on_compact (show Continuous fun y => w (d y) * g y by fun_prop))
    (on_compact (show Continuous fun y => w' (d y) * g y by fun_prop))]
  apply norm_integral_le_of_norm_le_const
  refine Eventually.of_forall fun y => ?_
  rw [← sub_mul,norm_mul,Real.norm_eq_abs (w _ - _)]
  exact mul_le_mul (he y).le (g.norm_coe_le_norm y) (norm_nonneg _)
    ((abs_nonneg _).trans (he y).le)

theorem labelled_continuous (h : μ ∗ ν = μ ∗ η) (ha : Compatible μ ν d)
    (hb : Compatible μ η d) (f : C(G,ℝ)) {w : ℝ → ℝ} (hw : Continuous w) :
    ∫ y, w (d y) * avg μ f y ∂ν = ∫ y, w (d y) * avg μ f y ∂η := by
  apply eq_of_forall_dist_le
  intro δ hδ
  let g := avg μ f
  let C := ‖g‖ * (ν.real univ + η.real univ)
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) (add_nonneg measureReal_nonneg measureReal_nonneg)
  let ε := δ/(C+1)
  have hε : 0 < ε := div_pos hδ (by linarith)
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn (-‖d‖) ‖d‖ w hw.continuousOn ε hε
  have he (y : G) : |P.eval (d y) - w (d y)| < ε :=
    hP _ (abs_le.mp (by simpa only [Real.norm_eq_abs] using d.norm_coe_le_norm y))
  have hv := weighted_dist (ν := ν) g (fun x => P.eval x) w P.continuous hw he
  have ht := weighted_dist (ν := η) g (fun x => P.eval x) w P.continuous hw he
  rw [dist_comm] at hv
  have H := labelled_polynomial h ha hb f P
  change (∫ y, P.eval (d y) * g y ∂ν) = ∫ y, P.eval (d y) * g y ∂η at H
  rw [H] at hv
  refine (dist_triangle _ _ _).trans ((add_le_add hv ht).trans ?_)
  calc
    _ = ε * C := by unfold C; ring
    _ ≤ ε * (C+1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
    _ = δ := div_mul_cancel₀ _ (by linarith : C+1 ≠ 0)

end PlanarTiling.Carrier
