import PlanarTiling.HaarCancellation

/-! Multiplication by an additive label. Only additivity on the measured
pairs is used. In particular the label need not be measurable off its carriers. -/
noncomputable section
namespace PlanarTiling.Carrier
open Set MeasureTheory Measure Function Filter Topology
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable {μ ν η : Measure G} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure η]

def Compatible (μ ν : Measure G) (d : C(G,ℝ)) : Prop :=
  ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, d (x+y) = d x + d y

def Matches (μ ν η : Measure G) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure η] (w : C(G,ℝ)) : Prop :=
  ∀ f : C(G,ℝ), avg μ (weighted ν w f) = avg μ (weighted η w f)

def translatedTest (p : G) (f : C(G,ℝ)) : C(G,ℝ) :=
  ⟨fun x => f (p+x),by fun_prop⟩

theorem convolution_read (μ ν : Measure G) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : C(G,ℝ)) (p : G) :
    avg μ (weighted ν 1 f) p = ∫ z, f (p+z) ∂(μ ∗ ν) := by
  rw [integral_conv (on_compact (by fun_prop))]
  simp only [avg_apply,weighted_apply,ContinuousMap.one_apply,one_mul,add_assoc]

theorem matches_one (h : μ ∗ ν = μ ∗ η) : Matches μ ν η 1 := by
  intro f
  ext p
  rw [convolution_read,convolution_read,h]

theorem transfer_identity {d : C(G,ℝ)} (ha : Compatible μ ν d)
    (f w : C(G,ℝ)) (p : G) :
    avg μ (weighted ν w (d * translatedTest p f)) 0 =
    weighted μ d (weighted ν w f) p + avg μ (weighted ν (d*w) f) p := by
  rw [avg_apply,weighted_apply,avg_apply,
    ← integral_add (on_compact (by fun_prop)) (on_compact (by fun_prop))]
  refine integral_congr_ae (ha.mono fun x hx => ?_)
  dsimp only
  rw [weighted_apply,weighted_apply,weighted_apply,zero_add,← integral_const_mul,
    ← integral_add (on_compact (by fun_prop)) (on_compact (by fun_prop))]
  refine integral_congr_ae (hx.mono fun y hy => ?_)
  simp only [ContinuousMap.mul_apply,translatedTest,ContinuousMap.coe_mk,hy,add_assoc]
  ring

theorem avg_add (f g : C(G,ℝ)) : avg μ (f+g) = avg μ f + avg μ g := by
  ext x
  simp only [avg_apply,ContinuousMap.add_apply]
  exact integral_add (on_compact (by fun_prop)) (on_compact (by fun_prop))

theorem Matches.multiply {d w : C(G,ℝ)} (h : Matches μ ν η w)
    (ha : Compatible μ ν d) (hb : Compatible μ η d) : Matches μ ν η (d*w) := by
  intro f
  have hsum : weighted μ d (weighted ν w f) + avg μ (weighted ν (d*w) f) =
      weighted μ d (weighted η w f) + avg μ (weighted η (d*w) f) := by
    ext p
    rw [ContinuousMap.add_apply,ContinuousMap.add_apply,← transfer_identity ha,
      ← transfer_identity hb,h]
  apply cancel_equal
  have he := congrArg (avg μ) hsum
  rw [avg_add,avg_add,avg_weighted d,avg_weighted d,h f] at he
  exact add_left_cancel he

end PlanarTiling.Carrier
