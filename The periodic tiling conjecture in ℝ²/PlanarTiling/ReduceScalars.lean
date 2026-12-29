import PlanarTiling.PrimeResidue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Specialization on a prescribed subalgebra. Outside that subalgebra the
extension by zero is used only to have functions on a common domain. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory
open scoped Pointwise
variable {I : Type} [Fintype I] {K : Type} [Field K]
variable {R : Subalgebra ℤ ℂ} (φ : R →+* K) {x y : ℂ}
open scoped Classical

def red (x : ℂ) : K := if h : x ∈ R then φ ⟨x,h⟩ else 0

theorem red_eq (hx : x ∈ R) : red φ x = φ ⟨x,hx⟩ := dif_pos hx

@[simp] theorem red_zero : red φ 0 = 0 := by
  rw [red_eq φ R.zero_mem]
  exact map_zero φ

@[simp] theorem red_one : red φ 1 = 1 := by
  rw [red_eq φ R.one_mem]
  exact map_one φ

theorem red_add (hx : x ∈ R) (hy : y ∈ R) : red φ (x+y) = red φ x + red φ y := by
  rw [red_eq φ (R.add_mem hx hy),red_eq φ hx,red_eq φ hy]
  exact map_add φ (⟨x,hx⟩ : R) ⟨y,hy⟩

theorem red_mul (hx : x ∈ R) (hy : y ∈ R) : red φ (x*y) = red φ x * red φ y := by
  rw [red_eq φ (R.mul_mem hx hy),red_eq φ hx,red_eq φ hy]
  exact map_mul φ (⟨x,hx⟩ : R) ⟨y,hy⟩

theorem red_sum (f : I → ℂ) (hf : ∀ i, f i ∈ R) :
    red φ (∑ i, f i) = ∑ i, red φ (f i) := by
  let g (i : I) : R := ⟨f i,hf i⟩
  have e : ∀ i, red φ (f i) = φ (g i) := fun i => red_eq φ (hf i)
  simp_rw [e]
  rw [← map_sum,red_eq φ (R.sum_mem fun i _ => hf i)]
  congr 1
  ext
  simp [g]

theorem red_ne (hx : x ∈ R) (hi : x⁻¹ ∈ R) (hn : x ≠ 0) : red φ x ≠ 0 := by
  apply left_ne_zero_of_mul (b := red φ x⁻¹)
  rw [← red_mul φ hx hi,mul_inv_cancel₀ hn,red_one]
  exact one_ne_zero

theorem integer_power_mem (hx : x ∈ R) (hi : x⁻¹ ∈ R) (n : ℤ) : x^n ∈ R := by
  cases n with
  | ofNat n => simpa using R.pow_mem hx n
  | negSucc n => simpa only [zpow_negSucc,inv_pow] using R.pow_mem hi (n+1)

end PlanarTiling.Frequency
