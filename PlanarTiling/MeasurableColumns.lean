import PlanarTiling.ProjectedSteps

/-! Section 8 for Lebesgue measurable tiles. All assertions
quantify over complements of the original representative. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}

open scoped Pointwise
open LinearWindow LineMass
variable {C U : Set ℝ} {t a l : ℝ} {e : Change} {v : Plane}
variable {V : Region}

theorem large_ae (h : V =ᶠ[ae volume] Ω) (S : Set ℝ) : Large V S = Large Ω S := by
  unfold Large
  rw [component_ae h]

theorem lemma81_ae (ha : Admissible Ω) (hc : Covers Ω A)
    (hab : ∃ a ∈ cols A, ∃ b ∈ cols A, b ∉ component Ω (cols A) a) :
    LocFinite (cols A) ∧ LocFinite {t : ℝ | ∃ a ∈ cols A, ∃ b ∈ cols A,
      b ∉ component Ω (cols A) a ∧ t = a-b} := by
  obtain ⟨V,_,hm,ha',he,_⟩ := borel_subtile ha
  rw [← component_ae he] at hab ⊢
  exact lemma81 ha' hm (hc.congr_tile he) hab

theorem lemma82_ae (ha : Admissible Ω) :
    (∀ A, Covers Ω A → ∀ b ∈ cols A,
      Isolated Ω (cols A) b ∨ component Ω (cols A) b ∈ Large Ω (cols A)) ∧
    (∃ t, ColumnPeriod Ω t) ∧ (SomeColumn Ω → ∃ a, UniformHeight Ω a) ∧
    ∃ n : ℕ, ∀ A, Covers Ω A → (Large Ω (cols A)).Finite ∧
      (Large Ω (cols A)).ncard ≤ n := by
  obtain ⟨V,_,hm,ha',he,_⟩ := borel_subtile ha
  obtain ⟨hA,⟨t,ht,hB⟩,hC,n,hD⟩ := lemma82 ha' hm
  refine ⟨?_,⟨t,ht,?_⟩,?_,n,?_⟩
  · intro A hc b hb
    rw [← isolated_ae he,← component_ae he,← large_ae he]
    exact hA _ (hc.congr_tile he) b hb
  · intro A hc b hi
    exact hB _ (hc.congr_tile he) b ((isolated_ae he _ _).mpr hi)
  · intro hs
    obtain ⟨a,h⟩ := hC (some_ae he hs)
    exact ⟨a,uniform_ae he h⟩
  intro A hc
  rw [← large_ae he]
  exact hD _ (hc.congr_tile he)

theorem cor83_ae (ha : Admissible Ω) (hc : Covers Ω A)
    (h : TwoLong Ω (cols A)) : FLC (cols A) := by
  obtain ⟨V,_,hm,ha',he,_⟩ := borel_subtile ha
  unfold TwoLong at h
  rw [← large_ae he] at h
  exact cor83 ha' hm (hc.congr_tile he) h

end PlanarTiling.Project
