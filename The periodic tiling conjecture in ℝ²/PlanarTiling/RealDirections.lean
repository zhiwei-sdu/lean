import PlanarTiling.TangentDerivation
import PlanarTiling.SlopePencil

/-! A real change of coordinates makes any selected direction the
first variable. The second variable need only complete a generating pair. -/
noncomputable section
namespace PlanarTiling.Coordinates
open Function Polynomial
variable {A : Type} [CommRing A] [Algebra ℂ A] {u v : A}
open Flat

theorem onto_of_pair {π f : R →ₐ[ℂ] A} (hs : Surjective π)
    {P Q : R} (hP : f P = π x₁) (hQ : f Q = π x₂) : Surjective f := by
  have h : f.comp (evalAt P Q) = π := by
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      change f (evalAt P Q x₁) = π x₁
      rw [evalAt_first,hP]
    change f (evalAt P Q x₂) = π x₂
    rw [evalAt_second,hQ]
  intro a
  obtain ⟨T,rfl⟩ := hs a
  exact ⟨evalAt P Q T,DFunLike.congr_fun h T⟩

theorem direction_onto {π : R →ₐ[ℂ] A} (hs : Surjective π) {b : Plane} (hb : b ≠ 0) :
    ∃ a : A, Surjective (evalAt (Form (π x₁) (π x₂) b) a) := by
  let t := Form (π x₁) (π x₂) b
  by_cases he : b.1 = 0
  · have hn : (b.2:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr fun h => hb (Prod.ext he h)
    refine ⟨π x₁,onto_of_pair hs (evalAt_second t _) (Q := (b.2:ℂ)⁻¹ • x₁) ?_⟩
    rw [map_smul,evalAt_first,Form,he,Complex.ofReal_zero,zero_smul,zero_add,inv_smul_smul₀ hn]
  refine ⟨π x₂,onto_of_pair hs (P := (b.1:ℂ)⁻¹ • (x₁ - (b.2:ℂ) • x₂)) ?_
    (evalAt_second t _)⟩
  rw [map_smul,map_sub,map_smul,evalAt_first,evalAt_second,Form,add_sub_cancel_right,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr he)]

theorem detects [IsDomain A] {π : R →ₐ[ℂ] A} (hs : Surjective π)
    (h : ∀ b : Plane, b ≠ 0 → ∀ z : ℂ, Form (π x₁) (π x₂) b ≠ algebraMap ℂ A z) :
    Detects (π x₁) (π x₂) := by
  intro b hb
  obtain ⟨a,ha⟩ := direction_onto hs hb
  exact first_derivation (nonconstant (h b hb)) ha

end PlanarTiling.Coordinates
