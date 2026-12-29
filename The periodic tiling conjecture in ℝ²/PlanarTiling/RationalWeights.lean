import PlanarTiling.SeparateRates
import PlanarTiling.RateClasses

/-! An additive retraction is applied only to finite sums. On a
periodic row its action is controlled by the finitely many
coefficients in one period. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
open Project Shift
variable {A Ω : Region} {F H : Weight} {M : Config} {p : Plane} {S : Set ℝ}
variable {s : Finset Plane} {d : Plane → Plane} {g : ℝ → ℝ} {J : Finset ℝ}
variable {u : ℝ → ℝ → ℝ} {U : Set ℝ}
open LinearWindow

theorem normalize_additive (hc : c ≠ 0) :
    ∃ r : ℝ →+ ℝ, r c = 1 ∧ ∀ x, ∃ q : ℚ, r x = (q:ℝ) := by
  obtain ⟨ρ,hρ⟩ := Rates.rational_retraction
  let r : ℝ →+ ℝ := {
    toFun := fun z => (ρ (z/c) : ℝ)
    map_zero' := by simp
    map_add' := fun a b => by simp only [add_div,map_add,Rat.cast_add] }
  have h₁ : ρ 1 = 1 := by simpa using hρ 1
  exact ⟨r,by change (ρ (c/c):ℝ) = 1; rw [div_self hc,h₁,Rat.cast_one],
    fun _ => ⟨_,rfl⟩⟩

theorem map_finite_sum (r : ℝ →+ ℝ) (hf : (support w).Finite) :
    r (∑ᶠ i, w i) = ∑ᶠ i, r (w i) := by
  classical
  have hv : support (fun i => r (w i)) ⊆ ↑hf.toFinset := by
    intro i hi
    exact hf.mem_toFinset.mpr (fun hx => hi (by simp only [hx,map_zero]))
  rw [finsum_eq_sum_of_support_subset _ hf.coe_toFinset.ge,
    finsum_eq_sum_of_support_subset _ hv,map_sum]

theorem map_constant (r : ℝ →+ ℝ) (hw : Tame w) (hb : Bornology.IsBounded U)
    (h : Constant (light U) w c) :
    Constant (light U) (fun x => r (w x)) (r c) := by
  filter_upwards [h] with x hx
  rw [← hx,LinearWindow.sum,LinearWindow.sum,
    map_finite_sum r (finite_sum (by rwa [light_support]) hw.1 x)]
  apply finsum_congr
  intro i
  by_cases he : x-i ∈ U
  · rw [light_on he,mul_one,mul_one]
  rw [light_off he,mul_zero,mul_zero,map_zero]

theorem map_charge (r : ℝ →+ ℝ) (hw : Tame w) (ha : 0 < a) :
    charge (fun x => r (w x)) 0 a = r (charge w 0 a) := by
  rw [charge,charge,map_finite_sum r (finite_charge hw.1 _ _)]
  apply finsum_congr
  intro z
  rw [span_eq ha.le]
  split <;> simp

theorem finite_periodic_range (hw : Tame w) (ha : 0 < a) (hp : Periodic w a) :
    (range w).Finite := by
  apply (((Project.baseZ_finite hw.1 a).image w).insert 0).subset
  rintro _ ⟨x,rfl⟩
  obtain ⟨k,hk,_⟩ := Strip.offset_unique ha x
  by_cases hz : w x = 0
  · exact Or.inl hz
  exact Or.inr ⟨_,⟨(hp.int_mul k x).trans_ne hz,hk⟩,hp.int_mul k x⟩

theorem map_tame (r : ℝ →+ ℝ) (hw : Tame w) (hf : (range w).Finite) :
    Tame (fun x => r (w x)) := by
  obtain ⟨K,hK⟩ := (hf.image (fun y => |r y| / |y|)).bddAbove
  have h (x) : |r (w x)| ≤ max K 0 * |w x| := by
    by_cases hx : w x = 0
    · simp [hx]
    exact (div_le_iff₀ (abs_pos.mpr hx)).mp (le_max_of_le_left (hK
      (mem_image_of_mem _ (mem_range_self x))))
  refine ⟨hw.1.mono (fun x hx hz => hx (by simp only [hz,map_zero])),?_⟩
  intro R
  obtain ⟨C,hC⟩ := hw.2 R
  refine ⟨max K 0 * C,?_⟩
  intro x s hs
  refine le_trans (Finset.sum_le_sum fun i _ => h i) ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hC x s hs) (le_max_right _ _)

end PlanarTiling.LineMass
