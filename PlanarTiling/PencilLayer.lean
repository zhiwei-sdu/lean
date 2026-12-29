import PlanarTiling.PencilRank

/-! Enlarge a finite-dimensional space by the next layer of a pencil
of commuting operators. Only the new directions need generators. -/
noncomputable section
namespace PlanarTiling.Pencil
open Function Module
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
variable {X Y : Module.End ℂ V} {M : Submodule ℂ V} {L : E →ₗ[ℂ] V}

def extend (M : Submodule ℂ V) (L : E →ₗ[ℂ] V) := M ⊔ LinearMap.range L

theorem base_le (M : Submodule ℂ V) (L : E →ₗ[ℂ] V) : M ≤ extend M L := le_sup_left

theorem image_mem (M : Submodule ℂ V) (L : E →ₗ[ℂ] V) (u : E) :
    L u ∈ extend M L := Submodule.mem_sup_right (LinearMap.mem_range_self _ _)

theorem extend_finite [FiniteDimensional ℂ M] [FiniteDimensional ℂ E] (L : E →ₗ[ℂ] V) :
    FiniteDimensional ℂ (extend M L) := by
  unfold extend
  infer_instance

structure Layer (X Y : Module.End ℂ V) (M : Submodule ℂ V) (L : E →ₗ[ℂ] V) : Prop where
  left : ∀ u ∈ M, X u ∈ extend M L
  right : ∀ u ∈ M, Y u ∈ extend M L
  replaceX : ∀ u, ∃ v, X (L u) - Y (L v) ∈ extend M L
  replaceY : ∀ z : ℂ, ∀ u, ∃ v, Y (L u) - (X (L v) - z • Y (L v)) ∈ extend M L

def topMap (Y : Module.End ℂ V) (M : Submodule ℂ V) (L : E →ₗ[ℂ] V) :=
  (extend M L).mkQ ∘ₗ Y ∘ₗ L

theorem Layer.drop [FiniteDimensional ℂ E] [Nontrivial E] (h : Layer X Y M L) :
    finrank ℂ (LinearMap.range (topMap Y M L)) < finrank ℂ E := by
  apply range_drop (X := topMap X M L)
  · intro u
    obtain ⟨v,hv⟩ := h.replaceX u
    exact ⟨v,(Submodule.Quotient.eq _).mpr hv⟩
  intro z u
  obtain ⟨v,hv⟩ := h.replaceY z u
  refine ⟨v,?_⟩
  have he : (extend M L).mkQ (Y (L u)) =
      (extend M L).mkQ (X (L v) - z • Y (L v)) := (Submodule.Quotient.eq _).mpr hv
  rw [map_sub,map_smul] at he
  exact he

theorem section_of_range (Y : Module.End ℂ V) (M : Submodule ℂ V) (L : E →ₗ[ℂ] V) :
    ∃ s : LinearMap.range (topMap Y M L) →ₗ[ℂ] E,
      ∀ u, Y (L u) - Y (L (s ((topMap Y M L).rangeRestrict u))) ∈ extend M L := by
  let A := topMap Y M L
  obtain ⟨s,hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  exact ⟨s,fun u => (Submodule.Quotient.eq _).mp
    (congrArg Subtype.val (LinearMap.congr_fun hs (A.rangeRestrict u)).symm)⟩

end PlanarTiling.Pencil
