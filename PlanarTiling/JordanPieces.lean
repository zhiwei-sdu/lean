import Mathlib.MeasureTheory.Measure.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-! Restricting the two Jordan parts keeps them mutually singular.
Carriers of complex measures are expressed by equality after restriction. -/
noncomputable section
namespace PlanarTiling.Carrier
open Set MeasureTheory Measure Function Filter Topology
variable {X : Type*} [MeasurableSpace X] {s : SignedMeasure X} {B : ComplexMeasure X}
  {A : Set X}

abbrev plus (s : SignedMeasure X) := s.toJordanDecomposition.posPart
abbrev minus (s : SignedMeasure X) := s.toJordanDecomposition.negPart

theorem jordan_diff (s : SignedMeasure X) :
    (plus s).toSignedMeasure - (minus s).toSignedMeasure = s :=
  s.toSignedMeasure_toJordanDecomposition

theorem jordan_restrict (s : SignedMeasure X) (ha : MeasurableSet A) :
    plus (s.restrict A) = (plus s).restrict A ∧ minus (s.restrict A) = (minus s).restrict A := by
  let j := s.toJordanDecomposition
  let j' : JordanDecomposition X := {
    posPart := (plus s).restrict A
    negPart := (minus s).restrict A
    mutuallySingular := ((j.mutuallySingular.restrict A).symm.restrict A).symm }
  have he : SignedMeasure.toJordanDecomposition (s.restrict A) = j' := by
    apply SignedMeasure.toJordanDecomposition_eq
    have h := congrArg (fun t : SignedMeasure X => t.restrict A) (jordan_diff s)
    dsimp only at h
    rw [VectorMeasure.restrict_sub,
      toSignedMeasure_restrict_eq_restrict_toSignedMeasure _ _ ha,
      toSignedMeasure_restrict_eq_restrict_toSignedMeasure _ _ ha] at h
    exact h.symm
  exact ⟨congrArg JordanDecomposition.posPart he,congrArg JordanDecomposition.negPart he⟩

theorem real_restrict (B : ComplexMeasure X) (ha : MeasurableSet A) :
    ComplexMeasure.re (B.restrict A) = (ComplexMeasure.re B).restrict A := by
  refine VectorMeasure.ext fun E hE => ?_
  rw [VectorMeasure.restrict_apply _ ha hE]
  change (B.restrict A E).re = (B (E ∩ A)).re
  rw [VectorMeasure.restrict_apply _ ha hE]

theorem imag_restrict (B : ComplexMeasure X) (ha : MeasurableSet A) :
    ComplexMeasure.im (B.restrict A) = (ComplexMeasure.im B).restrict A := by
  refine VectorMeasure.ext fun E hE => ?_
  rw [VectorMeasure.restrict_apply _ ha hE]
  change (B.restrict A E).im = (B (E ∩ A)).im
  rw [VectorMeasure.restrict_apply _ ha hE]

theorem ae_on_carrier {ν : Measure X} (ha : MeasurableSet A) (h : ν.restrict A = ν) :
    ∀ᵐ a ∂ν, a ∈ A := by
  rw [← h]
  exact ae_restrict_mem ha

theorem jordan_carrier (ha : MeasurableSet A) (h : s.restrict A = s) :
    (∀ᵐ x ∂plus s, x ∈ A) ∧ (∀ᵐ x ∂minus s, x ∈ A) := by
  have e := jordan_restrict s ha
  rw [h] at e
  exact ⟨ae_on_carrier ha e.1.symm,ae_on_carrier ha e.2.symm⟩

theorem jordan_event {d : X → ℝ} (hd : Measurable d) (h : (plus s).map d = (minus s).map d)
    {E : Set ℝ} (hE : MeasurableSet E) : s (d ⁻¹' E) = 0 := by
  have he := congrArg (fun ν : Measure ℝ => ν E) h
  dsimp only at he
  rw [Measure.map_apply hd hE,Measure.map_apply hd hE] at he
  have hs := congrArg (fun r : SignedMeasure X => r (d ⁻¹' E)) (jordan_diff s)
  dsimp only at hs
  rw [VectorMeasure.sub_apply,toSignedMeasure_apply_measurable (hE.preimage hd),
    toSignedMeasure_apply_measurable (hE.preimage hd)] at hs
  rw [← hs,measureReal_def,measureReal_def,he,sub_eq_zero]

end PlanarTiling.Carrier
