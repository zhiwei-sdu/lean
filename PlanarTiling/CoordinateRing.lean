import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Two algebraic coordinates and their partial derivatives. -/
noncomputable section
namespace PlanarTiling.Coordinates
open Function Polynomial
variable {A : Type} [CommRing A] [Algebra ℂ A] {u v : A}

abbrev R := Polynomial (Polynomial ℂ)
abbrev x₁ : R := C X
abbrev x₂ : R := X

def evalAt (u v : A) : R →ₐ[ℂ] A := aevalTower (aeval u) v

theorem evalAt_first (u v : A) : evalAt u v x₁ = u := by
  rw [evalAt,x₁,aevalTower_C,aeval_X]

theorem evalAt_second (u v : A) : evalAt u v x₂ = v := aevalTower_X _ _

def dx : Derivation ℂ R R :=
  PolynomialModule.equivPolynomialSelf.compDer (derivative' (R := ℂ)).mapCoeffs

def dy : Derivation ℂ R R := (derivative' (R := Polynomial ℂ)).restrictScalars ℂ

theorem dx_first : dx x₁ = 1 := by
  simp [dx,x₁,← monomial_zero_left]
  rw [monomial_zero_left,C_1]

theorem dy_eq (P : R) : dy P = derivative P := rfl

theorem dy_first : dy x₁ = 0 := derivative_C

theorem nonconstant [IsDomain A] (h : ∀ z : ℂ, u ≠ algebraMap ℂ A z) :
    Transcendental ℂ u := by
  intro ha
  have hi := ha.isIntegral
  have hd : (minpoly ℂ u).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hi)
  have he := minpoly.aeval ℂ u
  rw [eq_X_add_C_of_degree_eq_one hd,(minpoly.monic hi).leadingCoeff,C_1,one_mul,
    aeval_add,aeval_X,aeval_C,add_eq_zero_iff_eq_neg] at he
  exact h (-((minpoly ℂ u).coeff 0)) (by rw [map_neg]; exact he)

theorem nonzero_coeff [IsDomain A] (hu : Transcendental ℂ u)
    {a : Polynomial ℂ} (ha : a ≠ 0) : evalAt u v (C a) ≠ 0 := by
  rw [evalAt,aevalTower_C]
  exact fun h => ha ((transcendental_iff_injective.mp hu) (h.trans (map_zero _).symm))

end PlanarTiling.Coordinates
