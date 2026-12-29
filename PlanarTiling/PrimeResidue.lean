import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Analysis.Complex.Basic

/-! Positive characteristic specialization of a finite list of complex
numbers. An inverse explicitly included in the list stays an inverse. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function
open scoped Pointwise
variable {I : Type} [Fintype I] {K : Type} [Field K]

theorem int_jacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  by_cases h : P = ⊥
  · subst P
    apply bot_unique
    intro x hx
    have ht := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx 3)
    rw [Ideal.mem_bot]
    omega
  letI := IsPrime.to_maximal_ideal h
  exact Ideal.jacobson_eq_self_of_isMaximal

theorem field_prime (K : Type) [Field K] [Algebra.FiniteType ℤ K] :
    (ringChar K).Prime := by
  letI := int_jacobson
  letI := finite_of_finite_type_of_isJacobsonRing ℤ K
  letI := Algebra.IsIntegral.of_finite ℤ K
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp|he
  · exact hp
  haveI : CharP K 0 := he ▸ ringChar.charP K
  letI := CharP.charP_to_charZero K
  have hi : Injective (algebraMap ℤ K) := by
    intro a b h
    apply Int.cast_injective (α := K)
    simpa using h
  have hf := isField_of_isIntegral_of_isField hi (Field.toIsField K)
  obtain ⟨b,hb⟩ := hf.mul_inv_cancel (show (2:ℤ) ≠ 0 by decide)
  omega

theorem residue_field (S : Set ℂ) (hs : S.Finite) :
    ∃ (R : Subalgebra ℤ ℂ), S ⊆ R ∧ ∃ (K : Type) (_ : Field K)
      (p : ℕ) (_ : Fact p.Prime) (_ : CharP K p), Nonempty (R →+* K) := by
  let R := Algebra.adjoin ℤ S
  letI : Algebra.FiniteType ℤ R := Algebra.FiniteType.adjoin_of_finite hs
  obtain ⟨m,hm⟩ := Ideal.exists_maximal R
  letI := Ideal.Quotient.field m
  let K := R ⧸ m
  letI : Algebra.FiniteType ℤ K := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ m)
    (Ideal.Quotient.mkₐ_surjective ℤ m)
  exact ⟨R,Algebra.subset_adjoin,K,inferInstance,ringChar K,⟨field_prime K⟩,
    ringChar.charP K,⟨Ideal.Quotient.mk m⟩⟩

end PlanarTiling.Frequency
