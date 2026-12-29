import PlanarTiling.JordanPieces
import Mathlib.MeasureTheory.Group.IntegralConvolution

/-! The convolution of a finite positive measure with a finite complex
measure, expanded into four positive convolutions via Jordan decomposition. -/
noncomputable section
namespace PlanarTiling.Carrier
open Set MeasureTheory Measure Function Filter Topology
variable {X : Type*} [MeasurableSpace X] {s : SignedMeasure X} {B : ComplexMeasure X}
  {A : Set X}
variable [AddCommMonoid X]
variable {μ : Measure X} [IsFiniteMeasure μ]

def signedConv (μ : Measure X) [IsFiniteMeasure μ] (s : SignedMeasure X) : SignedMeasure X :=
  (μ ∗ plus s).toSignedMeasure - (μ ∗ minus s).toSignedMeasure

def complexConv (μ : Measure X) [IsFiniteMeasure μ] (B : ComplexMeasure X) : ComplexMeasure X :=
  (signedConv μ (ComplexMeasure.re B)).toComplexMeasure (signedConv μ (ComplexMeasure.im B))

theorem signed_zero : signedConv μ s = 0 ↔ μ ∗ plus s = μ ∗ minus s := by
  rw [signedConv,sub_eq_zero,toSignedMeasure_eq_toSignedMeasure_iff]

theorem parts_zero : complexConv μ B = 0 ↔
    signedConv μ (ComplexMeasure.re B) = 0 ∧ signedConv μ (ComplexMeasure.im B) = 0 := by
  constructor
  · intro h
    exact ⟨(congrArg ComplexMeasure.re h).trans (map_zero _),
      (congrArg ComplexMeasure.im h).trans (map_zero _)⟩
  rintro ⟨hr,hi⟩
  rw [complexConv,hr,hi]
  exact VectorMeasure.ext fun i _ => by rfl

theorem signed_level (ha : MeasurableSet A) :
    signedConv μ (s.restrict A) = 0 ↔ μ ∗ (plus s).restrict A = μ ∗ (minus s).restrict A := by
  rw [signed_zero,(jordan_restrict s ha).1,(jordan_restrict s ha).2]

theorem parts_level (ha : MeasurableSet A) :
    complexConv μ (B.restrict A) = 0 ↔
      signedConv μ ((ComplexMeasure.re B).restrict A) = 0 ∧
      signedConv μ ((ComplexMeasure.im B).restrict A) = 0 := by
  rw [parts_zero,real_restrict _ ha,imag_restrict _ ha]

end PlanarTiling.Carrier
