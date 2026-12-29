import PlanarTiling.ExtendCarrier
import PlanarTiling.SignedCarriers

/-! Lemma 3.1 on any compact, second countable Hausdorff abelian group.
The pushforward is tested on the carrier itself. Every measurable extension
from that carrier gives the same zero complex measure. -/
noncomputable section
namespace PlanarTiling.Carrier
open Set MeasureTheory Measure Function Filter Topology
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable {μ ν η : Measure G} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure η]
variable {K L : Set G} {d : C(G,ℝ)} {f : G →+ ℝ} {s : SignedMeasure G} {B : ComplexMeasure G}

theorem push_carrier {X : Type*} [MeasurableSpace X] {B : ComplexMeasure X}
    {L : Set X} {f : X → ℝ} (hl : MeasurableSet L) (hB : B.restrict L = B)
    (he : ∀ E : Set ℝ, MeasurableSet E → B (L ∩ f ⁻¹' E) = 0)
    {g : X → ℝ} (hg : Measurable g) (hk : EqOn g f L) : B.map g = 0 := by
  refine VectorMeasure.ext fun E hE => ?_
  rw [VectorMeasure.map_apply B hg hE,VectorMeasure.zero_apply]
  have hh : L ∩ f ⁻¹' E = g ⁻¹' E ∩ L := by
    ext x
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨by change g x ∈ E; rwa [hk h],h⟩
    rintro ⟨h,h'⟩
    exact ⟨h',by change f x ∈ E; rwa [← hk h']⟩
  have h := he E hE
  rwa [hh,← VectorMeasure.restrict_apply B hl (hE.preimage hg),hB] at h

theorem lemma31 (hμ : μ ≠ 0) (h : complexConv μ B = 0)
    (hk : IsCompact K) (hl : IsCompact L) (hm : ∀ᵐ x ∂μ, x ∈ K) (hB : B.restrict L = B)
    (hf : ContinuousOn f K) (hg : ContinuousOn f L) :
    (∀ E : Set ℝ, MeasurableSet E →
        MeasurableSet (L ∩ f ⁻¹' E) ∧ B (L ∩ f ⁻¹' E) = 0) ∧
    (∃ g : G → ℝ, Measurable g ∧ EqOn g f L ∧ B.map g = 0) ∧
    (∀ g : G → ℝ, Measurable g → EqOn g f L → B.map g = 0) ∧
    ∀ c : ℝ, complexConv μ (B.restrict (L ∩ f ⁻¹' {c})) = 0 := by
  have hL := hl.isClosed.measurableSet
  obtain ⟨d,he,ha⟩ := extend_labels hk hl hf hg
  have hmeas (E : Set ℝ) (hE : MeasurableSet E) : MeasurableSet (L ∩ f ⁻¹' E) := by
    rw [carrier_preimage he]
    exact (hE.preimage d.continuous.measurable).inter hL
  obtain ⟨hr,hi⟩ := parts_zero.mp h
  have hre : (ComplexMeasure.re B).restrict L = ComplexMeasure.re B := by
    rw [← real_restrict B hL,hB]
  have him : (ComplexMeasure.im B).restrict L = ComplexMeasure.im B := by
    rw [← imag_restrict B hL,hB]
  obtain ⟨hr₁,hr₂⟩ := signed_carriers hμ hm hL hre hr he ha
  obtain ⟨hi₁,hi₂⟩ := signed_carriers hμ hm hL him hi he ha
  have hz (E : Set ℝ) (hE : MeasurableSet E) : B (L ∩ f ⁻¹' E) = 0 :=
    Complex.ext (hr₁ E hE) (hi₁ E hE)
  refine ⟨fun E hE => ⟨hmeas E hE,hz E hE⟩,
    ⟨d,d.continuous.measurable,he,push_carrier hL hB hz d.continuous.measurable he⟩,
    fun _ h₁ h₂ => push_carrier hL hB hz h₁ h₂,?_⟩
  intro c
  exact (parts_level (hmeas _ (measurableSet_singleton c))).mpr ⟨hr₂ c,hi₂ c⟩

end PlanarTiling.Carrier
