import PlanarTiling.SingleProduct

/-! Both branches need just one assertion about a recurrent cover
carrying an integer difference equation. This is kept as an explicit
hypothesis so that its proof can be audited separately. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}


def ProjectionPeriod : Prop :=
  ∀ (Ω A : Region), Admissible Ω → MeasurableSet Ω → Covers Ω A →
    Recurrent A → InitialProduct A → (FLC (cols A) ∨ ∃ a, UniformHeight Ω a) →
    ∃ t : ℝ, 0 < t ∧ Repeats (cols A) t

theorem ProjectionPeriod.first (h : ProjectionPeriod) : FLCProjectionTask := by
  rintro Ω ha hm ⟨A,hc,hl⟩
  obtain ⟨B,hB,hf,hr,hp⟩ := product_with_flc_projection ha hm hc hl
  obtain ⟨t,ht,he⟩ := h _ _ ha hm hB hr (initial_of_flc hf hp) (Or.inl hf)
  exact ⟨B,t,hB,hr.1,hr.2.1,ht,he⟩

theorem ProjectionPeriod.second (h : ProjectionPeriod) : SingleProjectionTask := by
  apply single_of_period
  intro Ω ha hm hn hi A hc hr
  exact h _ _ ha hm hc hr (single_product ha hm hn hc) (Or.inr (uniform_of_some ha hm hi))

theorem A_of_projection_period (h : ProjectionPeriod) : TheoremA :=
  A_of_projection_tasks h.first h.second

end PlanarTiling.Project
