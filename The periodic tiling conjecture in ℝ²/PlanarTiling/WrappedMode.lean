import PlanarTiling.DilatedRelations
import PlanarTiling.PowerMode
import PlanarTiling.Cell

/-! A single quasi-period supplies all values needed for specialization.
After dilation absorb whole periods into the coefficients. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory
open scoped Pointwise
variable {I : Type} [Fintype I] {K : Type} [Field K]
variable {R : Subalgebra ℤ ℂ} {F : ℝ → ℂ} {b : I → ℝ} {a : I → ℂ}
    {h : ℝ} {z c : ℂ} {i : I}
open Cycle

def Palette (F : ℝ → ℂ) := ∀ S : Set ℝ, Bornology.IsBounded S → (F '' S).Finite

theorem Mode.wrap_formula (hf : Mode F h z) (hz : z ≠ 0) (x y : ℝ) :
    F (x+y) = z^⌊y/h⌋ * F (x+wrap h y) := by
  rw [← hf.orbit hz,add_assoc]
  simp [wrap]

theorem Mode.range_mem (hh : 0 < h) (hf : Mode F h z) (hz : z ≠ 0)
    (hm : z ∈ R) (hi : z⁻¹ ∈ R) (he : F '' Ico 0 h ⊆ R) (x : ℝ) : F x ∈ R := by
  have ht := hf.wrap_formula hz 0 x
  simp only [zero_add] at ht
  rw [ht]
  exact R.mul_mem (integer_power_mem hm hi _) (he (mem_image_of_mem F (wrap_in hh x)))

theorem specialize_relation (φ : R →+* K) (ha : ∀ j, a j ∈ R) (hf : ∀ x, F x ∈ R)
    (he : ∀ᵐ x ∂volume, ∑ j, a j * F (x+b j) = c) :
    ∃ d, ∀ᵐ x ∂volume, ∑ j, red φ (a j) * red φ (F (x+b j)) = d := by
  refine ⟨red φ c,?_⟩
  filter_upwards [he] with x hx
  rw [← hx,red_sum φ _ (fun j => R.mul_mem (ha j) (hf _))]
  exact Finset.sum_congr rfl fun j _ => (red_mul φ (ha j) (hf _)).symm

def slide (h : ℝ) (p k : ℕ) (b : I → ℝ) (j : I) := wrap h ((p^k) • b j)

theorem fold_relation (φ : R →+* K) (p : ℕ) [Fact p.Prime] [CharP K p]
    (ha : ∀ j, a j ∈ R) (hh : 0 < h) (hf : Mode F h z) (hz : z ≠ 0)
    (hm : z ∈ R) (hi : z⁻¹ ∈ R) (hs : F '' Ico 0 h ⊆ R)
    (hn : a i ≠ 0) (hu : (a i)⁻¹ ∈ R)
    (he : ∀ᵐ x ∂volume, ∑ j, a j * F (x+b j) = c) (k : ℕ) :
    ∃ (d : K) (v : I → K), v i ≠ 0 ∧
      ∀ᵐ x ∂volume, ∑ j, red φ (F (x+slide h p k b j)) * v j = d := by
  have hr := hf.range_mem hh hz hm hi hs
  obtain ⟨d,hd⟩ := dilations (f := fun x => red φ (F x))
    (specialize_relation φ ha hr he) p k
  let m (j : I) := ⌊((p^k) • b j)/h⌋
  have hw (j : I) : z^(m j) ∈ R := integer_power_mem hm hi _
  refine ⟨d,fun j => (red φ (a j))^(p^k) * red φ (z^(m j)),?_,?_⟩
  · apply mul_ne_zero (pow_ne_zero _ (red_ne φ (ha i) hu hn))
    apply red_ne φ (hw i) _ (zpow_ne_zero _ hz)
    rw [← zpow_neg]
    exact integer_power_mem hm hi _
  filter_upwards [hd] with x hx
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hx
  rw [hf.wrap_formula hz x ((p^k) • b j),red_mul φ (hw j) (hr _)]
  exact mul_comm _ _ |>.trans (mul_assoc _ _ _)

end PlanarTiling.Frequency
