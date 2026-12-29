import PlanarTiling.PencilStep

/-! A finite layer satisfying all pencil relations is contained in
a finite-dimensional joint invariant subspace. -/
noncomputable section
namespace PlanarTiling.Pencil
open Function Module
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
variable {X Y : Module.End ℂ V} {M : Submodule ℂ V} {L : E →ₗ[ℂ] V}

def Stable (X : Module.End ℂ V) (M : Submodule ℂ V) := ∀ a ∈ M, X a ∈ M

theorem close_layers (hc : Commute X Y) (n : ℕ) :
    ∀ (D : Type) [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D],
      finrank ℂ D ≤ n → ∀ (N : Submodule ℂ V) [FiniteDimensional ℂ N] (A : D →ₗ[ℂ] V),
        Layer X Y N A → ∃ B : Submodule ℂ V, FiniteDimensional ℂ B ∧
          extend N A ≤ B ∧ Stable X B ∧ Stable Y B := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D _ _ _ hd N _ A h
    cases subsingleton_or_nontrivial D with
    | inl hs =>
      have he : extend N A = N := by
        apply le_antisymm _ (base_le _ _)
        apply sup_le le_rfl
        rintro _ ⟨u,rfl⟩
        rw [Subsingleton.elim u 0,map_zero]
        exact N.zero_mem
      exact ⟨N,inferInstance,he.le,fun a ha => he ▸ h.left _ ha,fun a ha => he ▸ h.right _ ha⟩
    | inr hs =>
      let G := LinearMap.range (topMap Y N A)
      obtain ⟨s,hs⟩ := section_of_range Y N A
      have hl := h.advance (s := s) hc (fun u => ⟨_,hs u⟩)
      haveI := extend_finite (M := N) A
      obtain ⟨B,hB,hAB,hX,hY⟩ := ih _ (h.drop.trans_le hd) G le_rfl
        (extend N A) (nextMap Y A s) hl
      exact ⟨B,hB,(base_le _ _).trans hAB,hX,hY⟩

theorem finite_closure (hc : Commute X Y) [FiniteDimensional ℂ E]
    (hX : ∀ u, ∃ v, X (L u) - Y (L v) ∈ LinearMap.range L)
    (hY : ∀ z : ℂ, ∀ u, ∃ v, Y (L u) - (X (L v) - z • Y (L v)) ∈ LinearMap.range L) :
    ∃ B : Submodule ℂ V, FiniteDimensional ℂ B ∧ LinearMap.range L ≤ B ∧
      Stable X B ∧ Stable Y B := by
  have he : extend ⊥ L = LinearMap.range L := bot_sup_eq _
  have h : Layer X Y ⊥ L := by
    constructor
    · intro u hu
      rw [show u = 0 from hu,map_zero]
      exact Submodule.zero_mem _
    · intro u hu
      rw [show u = 0 from hu,map_zero]
      exact Submodule.zero_mem _
    · simpa only [he] using hX
    simpa only [he] using hY
  have ht := close_layers hc _ E le_rfl ⊥ L h
  rwa [he] at ht

theorem Stable.addScale (hx : Stable X M) (hy : Stable Y M) (z : ℂ) :
    Stable (X + z • Y) M :=
  fun u hu => M.add_mem (hx u hu) (M.smul_mem _ (hy u hu))

end PlanarTiling.Pencil
