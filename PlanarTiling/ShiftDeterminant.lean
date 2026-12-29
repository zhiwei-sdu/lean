import PlanarTiling.Relations
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! A determinant of translations on any additive commutative group.
Each row of a homogeneous system contributes one small shift for
each colour. No linear independence of the shifts is required. -/
noncomputable section
namespace PlanarTiling.Shift
open AddMonoidAlgebra Equiv
variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G]

theorem crossterms (D : Matrix I I (RingOf ℤ G)) (F : I → G → ℤ)
    (h : ∀ i, ∑ j, act (D i j) (F j) = 0) (k : I) :
    act D.det (F k) = 0 := by
  have e : ∑ j, act ((D.adjugate * D) k j) (F j) = 0 := by
    funext x
    simp only [Matrix.mul_apply,Finset.sum_apply,act_sum,act_mul,Pi.zero_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_apply,← act_finite_sum,h,act_vanish]
    rfl
  rw [Matrix.adjugate_mul,Finset.sum_eq_single k] at e
  · simpa using e
  · intro j _ hne
    simp [hne.symm,act_null]
  · simp

def signedPerm (σ : Perm I) : ℤ := Perm.sign σ

def permSum (v : I → I → G) (σ : Perm I) : G := ∑ i, v (σ i) i

def shiftMatrix (v : I → I → G) : Matrix I I (RingOf ℤ G) :=
  Matrix.of (fun i j => single (v i j) 1)

omit [Fintype I] in
theorem prod_mono (s : Finset I) (v : I → G) :
    (∏ i ∈ s, single (v i) (1 : ℤ)) = single (∑ i ∈ s, v i) 1 := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.sum_empty]; rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,ih,single_mul_single,one_mul]

theorem shift_det (v : I → I → G) :
    (shiftMatrix v).det = mask ℤ Finset.univ signedPerm (permSum v) := by
  rw [Matrix.det_apply',mask]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [shiftMatrix,Matrix.of_apply,prod_mono,permSum,signedPerm,Int.cast_id]
  rw [← zsmul_eq_mul,smul_single,zsmul_eq_mul,Int.cast_id,mul_one]

theorem shift_system (v : I → I → G) (F : I → G → ℤ)
    (h : ∀ i x, ∑ j, F j (x+v i j) = 0) (k : I) :
    act (mask ℤ Finset.univ signedPerm (permSum v)) (F k) = 0 := by
  rw [← shift_det]
  apply crossterms _ F _ k
  intro i
  funext x
  simp only [shiftMatrix,Matrix.of_apply,Finset.sum_apply,act_single,one_mul,h,Pi.zero_apply]

end PlanarTiling.Shift
