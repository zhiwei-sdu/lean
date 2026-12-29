import PlanarTiling.ContinuousLabels

/-! Continuous tests yield equality of pushforwards and of convolutions
restricted to each individual level, including levels carrying atoms. -/
noncomputable section
namespace PlanarTiling.Carrier
open Set MeasureTheory Measure Function Filter Topology
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable {μ ν η : Measure G} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure η]
variable {d : C(G,ℝ)}

theorem push_eq (hμ : μ ≠ 0) (h : μ ∗ ν = μ ∗ η)
    (ha : Compatible μ ν d) (hb : Compatible μ η d) :
    ν.map d = η.map d := by
  haveI : NeZero μ := ⟨hμ⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro w
  rw [integral_map d.continuous.measurable.aemeasurable w.continuous.aestronglyMeasurable,
    integral_map d.continuous.measurable.aemeasurable w.continuous.aestronglyMeasurable]
  have H := labelled_continuous h ha hb 1 w.continuous
  have he (x : G) : avg μ 1 x = μ.real univ := by simp [avg_apply,integral_const]
  simp only [he,integral_mul_const] at H
  exact mul_right_cancel₀ measureReal_univ_pos.ne' H

def tent (c x : ℝ) := max 0 (1-|x-c|)

theorem tent_bounds (c x : ℝ) : 0 ≤ tent c x ∧ tent c x ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (abs_nonneg _))⟩

theorem tent_continuous (c : ℝ) (n : ℕ) : Continuous (fun x => (tent c x)^n) := by
  unfold tent
  fun_prop

omit [AddCommGroup G] [IsTopologicalAddGroup G] [T2Space G] [SecondCountableTopology G] in
theorem tendsto_level (ν : Measure G) [IsFiniteMeasure ν] (g d : C(G,ℝ)) (c : ℝ) :
    Tendsto (fun n : ℕ => ∫ y, tent c (d y)^n * g y ∂ν) atTop
      (𝓝 (∫ y in {z | d z = c}, g y ∂ν)) := by
  rw [← integral_indicator (measurableSet_eq_fun d.continuous.measurable measurable_const)]
  refine tendsto_integral_of_dominated_convergence (fun y => ‖g y‖) (fun n =>
    (((tent_continuous c n).comp d.continuous).mul g.continuous).aestronglyMeasurable)
    (on_compact g.continuous.norm) (fun n => Eventually.of_forall fun y => ?_)
    (Eventually.of_forall fun y => ?_)
  · have hb := tent_bounds c (d y)
    dsimp only
    rw [norm_mul,Real.norm_eq_abs (tent _ _ ^ _),abs_of_nonneg (pow_nonneg hb.1 n)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hb.1 hb.2)
  by_cases he : d y = c
  · simp only [indicator_of_mem (show y ∈ {z | d z = c} from he)]
    simp [tent,he]
  rw [indicator_of_notMem (show y ∉ {z | d z = c} from he)]
  have hlt : tent c (d y) < 1 := max_lt zero_lt_one
    (sub_lt_self _ (abs_pos.mpr (sub_ne_zero.mpr he)))
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (tent_bounds c (d y)).1 hlt).mul_const (g y)

theorem level_eq [TopologicalSpace.MetrizableSpace G] (h : μ ∗ ν = μ ∗ η) (ha : Compatible μ ν d) (hb : Compatible μ η d)
    (c : ℝ) : μ ∗ ν.restrict {z | d z = c} = μ ∗ η.restrict {z | d z = c} := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  let f : C(G,ℝ) := ⟨φ,φ.continuous⟩
  rw [conv_comm μ,conv_comm μ,integral_conv (on_compact φ.continuous),
    integral_conv (on_compact φ.continuous)]
  have he : (fun n : ℕ => ∫ y, tent c (d y)^n * avg μ f y ∂ν) =
      (fun n : ℕ => ∫ y, tent c (d y)^n * avg μ f y ∂η) :=
    funext fun n => labelled_continuous h ha hb f (tent_continuous c n)
  have hv := tendsto_level ν (avg μ f) d c
  rw [he] at hv
  exact tendsto_nhds_unique hv (tendsto_level η (avg μ f) d c)

end PlanarTiling.Carrier
