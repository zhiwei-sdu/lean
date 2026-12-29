import PlanarTiling.PeriodicProjection
import PlanarTiling.Sharp
import PlanarTiling.IntegerModel
import PlanarTiling.Rank
import PlanarTiling.Convolution

/-! Unconditional conclusions for the compact manuscript. -/
noncomputable section
namespace PlanarTiling
open Set MeasureTheory

/-- Every bounded positive-area Lebesgue-measurable translational
tile admits a presentation by cosets with a common period. -/
theorem theoremA : TheoremA :=
  Project.A_of_projection_period LineMass.projection_period

theorem problem209 : Problem209 := A_implies_209 theoremA

theorem common_period {Ω : Region} (ht : Tile Ω) :
    ∃ Λ, Covers Ω Λ ∧ HasPeriod Λ := by
  obtain ⟨Λ,hc,P,hP⟩ := theoremA Ω ht
  exact ⟨Λ,hc,hP.hasPeriod⟩

theorem proposition13 : Proposition13 := proposition13_of_A theoremA

theorem min_max_rank : IsLeast bestRanks 1 := sharp_identity theoremA theoremB

theorem min_max_dimension :
    IsLeast {r : ℕ | ∃ Ω, Tile Ω ∧ IsGreatest
      {k : ℕ | ∃ Λ, Covers Ω Λ ∧ Module.finrank ℝ (periodSpace Λ) = k} r} 1 := by
  simp only [← periodRank_eq_finrank]
  exact min_max_rank

theorem main_results :
    TheoremA ∧ TheoremB ∧ Problem209 ∧ ¬ Problem184 ∧ IsLeast bestRanks 1 ∧ Proposition13 :=
  ⟨theoremA,theoremB,problem209,not_problem184,min_max_rank,proposition13⟩

theorem periodic_cosets_from_sum {Ω Λ : Region} (ha : Bornology.IsBounded Ω)
    (hm : NullMeasurableSet Ω volume) (hp : 0 < volume Ω) (hc : Λ.Countable)
    (hs : ∀ᵐ x ∂volume, multiplicity Ω Λ x = 1) :
    ∃ Γ : Region, Γ.Countable ∧ (∀ᵐ x ∂volume, multiplicity Ω Γ x = 1) ∧
      ∃ P : Presentation, P.Realizes Γ ∧ P.u ≠ 0 ∧ Period Γ P.u := by
  obtain ⟨Γ,hΓ,P,hP⟩ := theoremA Ω ⟨⟨ha,hm,hp⟩,Λ,(covers_iff_sum _ _).mpr ⟨hc,hs⟩⟩
  exact ⟨Γ,hΓ.1,((covers_iff_sum _ _).mp hΓ).2,P,hP,P.nonzero,hP.2.symm ▸ P.common⟩

end PlanarTiling
