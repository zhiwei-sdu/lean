import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A strict dimension drop for two linear maps. If the range of Y
contains that of X and is covered by each X - zY, Y cannot be injective
on a nonzero finite-dimensional complex space. -/
noncomputable section
namespace PlanarTiling.Pencil
open Function Module
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]

theorem factor {X Y : E →ₗ[ℂ] V} (h : ∀ u, ∃ v, X u = Y v) :
    ∃ A : Module.End ℂ E, ∀ u, X u = Y (A u) := by
  let Z : E →ₗ[ℂ] LinearMap.range Y := X.codRestrict _
    (fun u => by obtain ⟨v,hv⟩ := h u; exact ⟨v,hv.symm⟩)
  obtain ⟨S,hS⟩ := Y.rangeRestrict.exists_rightInverse_of_surjective Y.range_rangeRestrict
  exact ⟨S.comp Z,fun u => congrArg Subtype.val (LinearMap.congr_fun hS (Z u)).symm⟩

theorem not_injective [FiniteDimensional ℂ E] [Nontrivial E] {X Y : E →ₗ[ℂ] V}
    (h : ∀ u, ∃ v, X u = Y v) (he : ∀ z : ℂ, ∀ u, ∃ v, Y u = X v - z • Y v) :
    ¬ Injective Y := by
  intro hi
  obtain ⟨A,hA⟩ := factor h
  obtain ⟨z,hz⟩ := A.exists_eigenvalue
  obtain ⟨u,hu⟩ := hz.exists_hasEigenvector
  let B : Module.End ℂ E := A - z • LinearMap.id
  have hs : Surjective B := by
    intro w
    obtain ⟨v,hv⟩ := he z w
    refine ⟨v,hi ?_⟩
    change Y (A v - z • v) = Y w
    rw [map_sub,map_smul,← hA,hv]
  have hn : B u = 0 := sub_eq_zero.mpr hu.apply_eq_smul
  exact hu.2 (LinearMap.injective_iff_surjective.mpr hs (hn.trans (map_zero B).symm))

theorem range_drop [FiniteDimensional ℂ E] [Nontrivial E] {X Y : E →ₗ[ℂ] V}
    (h : ∀ u, ∃ v, X u = Y v) (he : ∀ z : ℂ, ∀ u, ∃ v, Y u = X v - z • Y v) :
    finrank ℂ (LinearMap.range Y) < finrank ℂ E := by
  have hn : LinearMap.ker Y ≠ ⊥ := mt LinearMap.ker_eq_bot.mp (not_injective h he)
  haveI : Nontrivial (LinearMap.ker Y) := Submodule.nontrivial_iff_ne_bot.mpr hn
  have hp : 0 < finrank ℂ (LinearMap.ker Y) := Module.finrank_pos
  have ht := Y.finrank_range_add_finrank_ker
  omega

end PlanarTiling.Pencil
