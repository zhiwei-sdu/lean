import PlanarTiling.CoordinateRing
import PlanarTiling.DualDirection
import PlanarTiling.SlopePencil

/-! Evaluation of bivariate polynomials at the two commuting
infinitesimal translation operators. -/
noncomputable section
namespace PlanarTiling.Distribution
open Function Coordinates
variable {U : Region} {b : Plane} {T : Dual U}
    {I : Type} [Fintype I] {F : I → Dual U} {h : ℕ → I → Plane}
open Polynomial

theorem commute_second (U : Region) (p : Polynomial ℂ) :
    Commute (aeval (gen U e₁) p) (gen U e₂) := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact Algebra.commutes _ _
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | monomial n a h =>
    rw [pow_succ,← mul_assoc,map_mul,aeval_X]
    exact h.mul_left (gen_comm _ _ _)

def action (U : Region) : R →ₐ[ℂ] Module.End ℂ (Dual U) :=
  eval₂AlgHom' (aeval (gen U e₁)) (gen U e₂) (commute_second U)

theorem action_first (U : Region) : action U x₁ = gen U e₁ := by
  rw [action,x₁,eval₂AlgHom'_apply,eval₂_C]
  exact aeval_X _

theorem action_second (U : Region) : action U x₂ = gen U e₂ := by
  rw [action,x₂,eval₂AlgHom'_apply,eval₂_X]

def actionModule (U : Region) : Module R (Dual U) :=
  Module.compHom (Dual U) (action U).toRingHom

attribute [local instance] actionModule

theorem action_apply (q : R) (T : Dual U) : q • T = action U q T := rfl

theorem action_const (z : ℂ) (T : Dual U) :
    algebraMap ℂ R z • T = z • T := by
  rw [action_apply,AlgHom.commutes]
  rfl

theorem action_tower (U : Region) : IsScalarTower ℂ R (Dual U) :=
  IsScalarTower.of_algebraMap_smul action_const

theorem action_form (b : Plane) (T : Dual U) : Flat.Form x₁ x₂ b • T = gen U b T := by
  rw [action_apply,Flat.Form,map_add,map_smul,map_smul,action_first,action_second,
    LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,gen_components T b]

theorem coordinate_induction (P : R → Prop)
    (h₀ : ∀ z : ℂ, P (algebraMap ℂ R z)) (ha : ∀ a b, P a → P b → P (a+b))
    (h₁ : ∀ a, P a → P (x₁*a)) (h₂ : ∀ a, P a → P (x₂*a)) (q : R) : P q := by
  induction q using Polynomial.induction_on with
  | C p =>
    induction p using Polynomial.induction_on with
    | C z =>
      have h := h₀ z
      rw [Polynomial.algebraMap_apply,← C_eq_algebraMap] at h
      exact h
    | add p q hp hq => rw [map_add]; exact ha _ _ hp hq
    | monomial n a e =>
      rw [pow_succ,← mul_assoc,mul_comm,map_mul]
      exact h₁ _ e
  | add p q hp hq => exact ha _ _ hp hq
  | monomial n a e =>
    rw [pow_succ,← mul_assoc,mul_comm]
    exact h₂ _ e

end PlanarTiling.Distribution
