import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

/-! Section 3. Translation averages on continuous real functions.
All integration is against finite positive measures. -/
noncomputable section
namespace PlanarTiling.Carrier
open Set MeasureTheory Measure Function Filter Topology
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable {μ ν η : Measure G} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure η]

theorem on_compact {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [CompactSpace X] [OpensMeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f ρ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [AddCommGroup G] [IsTopologicalAddGroup G] [T2Space G] in
theorem swap_cont {f : G → G → ℝ} (hf : Continuous (uncurry f)) :
    ∫ x, ∫ y, f x y ∂ν ∂μ = ∫ y, ∫ x, f x y ∂μ ∂ν :=
  integral_integral_swap (on_compact hf)

omit [AddCommGroup G] [IsTopologicalAddGroup G] in
theorem continuous_avg {f : G → G → ℝ} (hf : Continuous (uncurry f)) :
    Continuous fun x => ∫ y, f x y ∂μ := by
  simpa using continuous_parametric_integral_of_continuous (μ := μ) hf isCompact_univ

def avg (μ : Measure G) [IsFiniteMeasure μ] (f : C(G,ℝ)) : C(G,ℝ) where
  toFun x := ∫ y, f (x+y) ∂μ
  continuous_toFun := continuous_avg (by unfold uncurry; fun_prop)

def back (μ : Measure G) [IsFiniteMeasure μ] (f : C(G,ℝ)) : C(G,ℝ) where
  toFun x := ∫ y, f (x-y) ∂μ
  continuous_toFun := continuous_avg (by unfold uncurry; fun_prop)

def weighted (μ : Measure G) [IsFiniteMeasure μ] (w f : C(G,ℝ)) : C(G,ℝ) where
  toFun x := ∫ y, w y * f (x+y) ∂μ
  continuous_toFun := continuous_avg (by unfold uncurry; fun_prop)

theorem avg_apply (f : C(G,ℝ)) (x : G) :
    avg μ f x = ∫ y, f (x+y) ∂μ := rfl
theorem back_apply (f : C(G,ℝ)) (x : G) :
    back μ f x = ∫ y, f (x-y) ∂μ := rfl
theorem weighted_apply (w f : C(G,ℝ)) (x : G) :
    weighted μ w f x = ∫ y, w y * f (x+y) ∂μ := rfl

theorem avg_sub (f g : C(G,ℝ)) : avg μ (f-g) = avg μ f - avg μ g := by
  ext x
  simp only [avg_apply,ContinuousMap.sub_apply]
  exact integral_sub (on_compact (by fun_prop)) (on_compact (by fun_prop))

theorem avg_back (f : C(G,ℝ)) : avg μ (back ν f) = back ν (avg μ f) := by
  ext x
  simp only [avg_apply,back_apply]
  rw [swap_cont (f := fun y z => f (x+y-z)) (by unfold uncurry; fun_prop)]
  simp only [sub_add_eq_add_sub]

theorem avg_weighted (w f : C(G,ℝ)) :
    avg μ (weighted ν w f) = weighted ν w (avg μ f) := by
  ext x
  simp only [avg_apply,weighted_apply]
  rw [swap_cont (f := fun y z => w z * f (x+y+z)) (by unfold uncurry; fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [integral_const_mul]
  simp only [add_right_comm x z]

theorem avg_zero : avg μ 0 = 0 := by ext; simp [avg_apply]
theorem back_zero : back μ 0 = 0 := by ext; simp [back_apply]
theorem weighted_zero (w : C(G,ℝ)) : weighted μ w 0 = 0 := by ext; simp [weighted_apply]

end PlanarTiling.Carrier
