import PlanarTiling.ReduceScalars
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Inconsistency of a finite system with a distinguished nonzero
coordinate can be witnessed using only finitely many scalars. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory
open scoped Pointwise
variable {I : Type} [Fintype I] {K : Type} [Field K]
open scoped Classical

def Solves {L : Type} [Field L] (ρ : ℂ → L) (P : Set (I → ℂ)) (i : I) (a : I → L) :=
  a i ≠ 0 ∧ ∀ r ∈ P, ∑ j, ρ (r j) * a j = 0

theorem forced_span (P : Set (I → ℂ)) (i : I)
    (h : ¬ ∃ a, Solves id P i a) :
    (Pi.single i 1 : I → ℂ) ∈ Submodule.span ℂ P := by
  by_contra hn
  let V := Submodule.span ℂ P
  obtain ⟨f,hf,he⟩ := LinearMap.exists_extend_of_notMem (0 : V →ₗ[ℂ] ℂ) hn 1
  apply h
  refine ⟨fun j => f (Pi.single j 1),he.trans_ne one_ne_zero,?_⟩
  intro r hr
  have e : ∑ j, r j • (Pi.single j 1 : I → ℂ) = r := by
    ext k
    simp [Finset.sum_apply,Pi.single_apply]
  have hv : f r = 0 := LinearMap.congr_fun hf ⟨r,Submodule.subset_span hr⟩
  have ht := congrArg f e
  rw [map_sum,hv] at ht
  simpa only [id_eq,map_smul,smul_eq_mul] using ht

theorem scalar_witness (P : Set (I → ℂ)) (hP : P.Finite) (i : I) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ R : Subalgebra ℤ ℂ, S ⊆ R →
    ∀ (L : Type) [Field L] (φ : R →+* L), (∃ a, Solves (red φ) P i a) →
      ∃ a, Solves id P i a := by
  by_cases h : ∃ a, Solves id P i a
  · exact ⟨∅,finite_empty,fun _ _ _ _ _ _ => h⟩
  letI := hP.fintype
  have he := forced_span P i h
  have hr : range (fun r : ↥P => r.val) = P := Subtype.range_coe
  rw [← hr,Submodule.mem_span_range_iff_exists_fun] at he
  obtain ⟨b,hb⟩ := he
  let S := range b ∪ range (fun v : ↥P × I => v.1.val v.2)
  refine ⟨S,(finite_range _).union (finite_range _),?_⟩
  rintro R hs L _ φ ⟨a,ha,hz⟩
  have hbR (r : ↥P) : b r ∈ R := hs (Or.inl (mem_range_self _))
  have hrR (r : ↥P) (j : I) : r.val j ∈ R := hs (Or.inr ⟨(r,j),rfl⟩)
  have H (j : I) : ∑ r : ↥P, red φ (b r) * red φ (r.val j) =
      red φ ((Pi.single i 1 : I → ℂ) j) := by
    rw [← hb,Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [red_sum φ _ (fun r => R.mul_mem (hbR r) (hrR r j))]
    exact Finset.sum_congr rfl fun r _ => (red_mul φ (hbR r) (hrR r j)).symm
  exfalso
  apply ha
  calc
    a i = ∑ j, red φ ((Pi.single i 1 : I → ℂ) j) * a j := by
      simp [Pi.single_apply,apply_ite (red φ)]
    _ = ∑ j, (∑ r : ↥P, red φ (b r) * red φ (r.val j)) * a j := by simp_rw [H]
    _ = ∑ r : ↥P, red φ (b r) * ∑ j, red φ (r.val j) * a j := by
      simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
      exact Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero fun r _ => by rw [hz r.val r.property,mul_zero]

end PlanarTiling.Frequency
