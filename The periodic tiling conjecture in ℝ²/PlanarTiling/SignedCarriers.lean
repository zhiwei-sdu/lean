import PlanarTiling.LabelFibres
import PlanarTiling.ComplexConvolution
import Mathlib.Topology.Metrizable.Urysohn

/-! The signed version of carrierwise disintegration, including the
measurability of the intersections with an otherwise arbitrary label. -/
noncomputable section
namespace PlanarTiling.Carrier
open Set MeasureTheory Measure Function Filter Topology
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable {μ ν η : Measure G} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure η]
variable {K L : Set G} {d : C(G,ℝ)} {f : G →+ ℝ} {s : SignedMeasure G} {B : ComplexMeasure G}

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [IsFiniteMeasure μ]
  [IsFiniteMeasure ν] [MeasurableSpace G] [BorelSpace G] [IsTopologicalAddGroup G] in
theorem carrier_preimage (he : EqOn d f L) (E : Set ℝ) :
    L ∩ f ⁻¹' E = d ⁻¹' E ∩ L := by
  ext x
  constructor
  · rintro ⟨hx,hx'⟩
    exact ⟨by change d x ∈ E; rwa [he hx],hx⟩
  rintro ⟨hx,hx'⟩
  exact ⟨hx',by change f x ∈ E; rwa [← he hx']⟩

omit [IsTopologicalAddGroup G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [BorelSpace G] in
theorem compatible_on (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ y ∂ν, y ∈ L)
    (ha : ∀ x ∈ K, ∀ y ∈ L, d (x+y) = d x + d y) : Compatible μ ν d :=
  hμ.mono fun x hx => hν.mono fun y hy => ha x hx y hy

theorem signed_carriers (hμ : μ ≠ 0) (hm : ∀ᵐ x ∂μ, x ∈ K)
    (hl : MeasurableSet L) (hs : s.restrict L = s) (h : signedConv μ s = 0)
    (he : EqOn d f L) (ha : ∀ x ∈ K, ∀ y ∈ L, d (x+y) = d x + d y) :
    (∀ E : Set ℝ, MeasurableSet E → s (L ∩ f ⁻¹' E) = 0) ∧
    ∀ c : ℝ, signedConv μ (s.restrict (L ∩ f ⁻¹' {c})) = 0 := by
  obtain ⟨h₁,h₂⟩ := jordan_carrier hl hs
  have hplus := compatible_on hm h₁ ha
  have hminus := compatible_on hm h₂ ha
  have hc := signed_zero.mp h
  have hd := d.continuous.measurable
  constructor
  · intro E hE
    rw [carrier_preimage he,← VectorMeasure.restrict_apply s hl (hE.preimage hd),hs]
    exact jordan_event hd (push_eq hμ hc hplus hminus) hE
  intro c
  have hE := (measurableSet_singleton c).preimage hd
  have hp := (jordan_restrict s hl)
  rw [hs] at hp
  rw [carrier_preimage he,signed_level (hE.inter hl),
    ← Measure.restrict_restrict hE,← Measure.restrict_restrict hE,← hp.1,← hp.2]
  exact level_eq hc hplus hminus c

end PlanarTiling.Carrier
