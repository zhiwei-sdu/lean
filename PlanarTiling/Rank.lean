import PlanarTiling.Plane
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The rank used in (1.2) agrees with the dimension of the span of
all periods. This statement does not assume discreteness. -/

noncomputable section
namespace PlanarTiling

def periodSpace (Λ : Region) : Submodule ℝ Plane :=
  Submodule.span ℝ {v | Period Λ v}

theorem span_of_full {Λ : Region} (hf : Full Λ) : periodSpace Λ = ⊤ := by
  obtain ⟨u,v,hd,hu,hv⟩ := hf
  have a : u ∈ periodSpace Λ := Submodule.subset_span hu
  have b : v ∈ periodSpace Λ := Submodule.subset_span hv
  apply top_unique
  intro w _
  have eq : (det w v / det u v) • u + (det u w / det u v) • v = w := by
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    all_goals field_simp
    all_goals unfold det; ring
  exact eq ▸ (periodSpace Λ).add_mem ((periodSpace Λ).smul_mem _ a)
    ((periodSpace Λ).smul_mem _ b)

theorem parallel {u v : Plane} (hu : u ≠ 0) (hd : det u v = 0) :
    ∃ c : ℝ, c • u = v := by
  unfold det at hd
  by_cases hx : u.1 = 0
  · have hy : u.2 ≠ 0 := fun h => hu (Prod.ext hx h)
    have hv : v.1 = 0 := by
      rw [hx,zero_mul,zero_sub,neg_eq_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_left hy
    exact ⟨v.2/u.2,Prod.ext (by simp [hx,hv]) (div_mul_cancel₀ _ hy)⟩
  · refine ⟨v.1/u.1,Prod.ext (div_mul_cancel₀ _ hx) ?_⟩
    change v.1/u.1*u.2 = v.2
    field_simp
    linarith

theorem periodRank_eq_finrank (Λ : Region) :
    periodRank Λ = Module.finrank ℝ (periodSpace Λ) := by
  classical
  by_cases hf : Full Λ
  · rw [periodRank,if_pos hf,span_of_full hf,finrank_top]
    simp [Plane,Module.finrank_prod]
  rw [periodRank,if_neg hf]
  by_cases hp : HasPeriod Λ
  · rw [if_pos hp]
    obtain ⟨u,hu,hu'⟩ := hp
    have he : periodSpace Λ = Submodule.span ℝ ({u} : Region) := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        intro v hv
        have hd : det u v = 0 := by
          by_contra hn
          exact hf ⟨u,v,hn,hu',hv⟩
        exact Submodule.mem_span_singleton.mpr (parallel hu hd)
      · exact Submodule.span_mono (Set.singleton_subset_iff.mpr hu')
    rw [he,finrank_span_singleton hu]
  · have he : periodSpace Λ = ⊥ := by
      apply bot_unique
      apply Submodule.span_le.mpr
      intro v hv
      have hz : v = 0 := by by_contra h; exact hp ⟨v,h,hv⟩
      rw [hz]
      exact (⊥ : Submodule ℝ Plane).zero_mem
    rw [if_neg hp,he,finrank_bot]

end PlanarTiling
