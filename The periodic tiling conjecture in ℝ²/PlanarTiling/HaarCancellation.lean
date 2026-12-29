import PlanarTiling.CompactAverage

/-! The kernel of convolution with a positive measure on a compact
commutative group does not grow when the operator is squared. -/
noncomputable section
namespace PlanarTiling.Carrier
open Set MeasureTheory Measure Function Filter Topology
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable {μ ν η : Measure G} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure η]

def pairing (f g : C(G,ℝ)) : ℝ := ∫ x, f x * g x ∂(addHaar : Measure G)

omit [SecondCountableTopology G] in
theorem pairing_zero (f : C(G,ℝ)) : pairing f 0 = 0 := by simp [pairing]
omit [SecondCountableTopology G] in
theorem zero_pairing (f : C(G,ℝ)) : pairing 0 f = 0 := by simp [pairing]

omit [SecondCountableTopology G] in
theorem pairing_nondegenerate {f : C(G,ℝ)} (h : pairing f f = 0) : f = 0 := by
  let H := (addHaar : Measure G)
  have hc : Continuous fun x => f x * f x := by fun_prop
  have hz : (fun x => f x * f x) =ᵐ[H] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (f x))
      (on_compact hc)).mp h
  have he := (Continuous.ae_eq_iff_eq H hc continuous_const).mp hz
  ext x
  exact mul_self_eq_zero.mp (congrFun he x)

theorem adjoint (μ : Measure G) [IsFiniteMeasure μ] (f g : C(G,ℝ)) :
    pairing (avg μ f) g = pairing f (back μ g) := by
  let H := (addHaar : Measure G)
  simp only [pairing,avg_apply,back_apply,← integral_mul_const,← integral_const_mul]
  rw [swap_cont (μ := H) (ν := μ) (f := fun x y => f (x+y) * g x)
        (by unfold uncurry; fun_prop),
      swap_cont (μ := H) (ν := μ) (f := fun x y => f x * g (x-y))
        (by unfold uncurry; fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simpa only [add_sub_cancel_right] using
    (integral_add_right_eq_self (μ := H) (fun x => f x * g (x-y)) y)

theorem kernel_adjoint {f : C(G,ℝ)} (h : avg μ f = 0) : back μ f = 0 := by
  apply pairing_nondegenerate
  rw [← adjoint,avg_back,h,back_zero,zero_pairing]

theorem cancel_square {f : C(G,ℝ)} (h : avg μ (avg μ f) = 0) : avg μ f = 0 := by
  apply pairing_nondegenerate
  rw [adjoint,kernel_adjoint h,pairing_zero]

theorem cancel_equal {f g : C(G,ℝ)} (h : avg μ (avg μ f) = avg μ (avg μ g)) :
    avg μ f = avg μ g := by
  rw [← sub_eq_zero,← avg_sub]
  apply cancel_square
  rw [avg_sub,avg_sub,sub_eq_zero,h]

end PlanarTiling.Carrier
