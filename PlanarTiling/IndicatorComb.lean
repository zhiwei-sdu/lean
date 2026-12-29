import PlanarTiling.RefineGrid
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! Weighted periodizations of an indicator. Over a bounded window
every possible nonzero term belongs to a common finite index set. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory
open scoped Pointwise
variable {I : Type} [Fintype I] {K : Type} [Field K]
open Metric
variable {t h R : ℝ} {P D : Set ℝ} {z c : ℂ} {w : Signal} {b : I → ℝ}
open scoped Classical

def lit (P : Set ℝ) (x : ℝ) : ℂ := if x ∈ P then 1 else 0

theorem lit_support (P : Set ℝ) : support (lit P) = P := by
  ext x
  simp [mem_support,lit]

theorem lit_kernel (hb : Bornology.IsBounded P) (hp : 0 < volume P) :
    ∃ R, Kernel (lit P) R := by
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball (0:ℝ)).mp hb
  refine ⟨|R|+1,by positivity,?_,?_⟩
  · rw [lit_support]
    exact hR.trans (ball_subset_ball (by linarith [le_abs_self R]))
  apply frequently_ae_iff.mpr
  change volume (support (lit P)) ≠ 0
  rw [lit_support]
  exact hp.ne'

def comb (P : Set ℝ) (h : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  ∑ᶠ n : ℤ, z^n * lit P (x-n*h)

theorem comb_mode (P : Set ℝ) (h : ℝ) (hz : z ≠ 0) : Mode (comb P h z) h z := by
  intro x
  unfold comb
  rw [mul_finsum]
  refine (finsum_eq_of_bijective _ (Equiv.addRight (1:ℤ)).bijective (fun n => ?_)).symm
  change z * (z^n * lit P (x-n*h)) = z^(n+1) * lit P (x+h-((n+1:ℤ):ℝ)*h)
  rw [Int.cast_add,Int.cast_one,zpow_add₀ hz,zpow_one]
  rw [show x+h-((n:ℝ)+1)*h = x-n*h by ring]
  ring

theorem comb_window (hb : Bornology.IsBounded P) (hh : h ≠ 0) (z : ℂ)
    {W : Set ℝ} (hw : Bornology.IsBounded W) :
    ∃ E : Finset ℤ, ∀ x ∈ W, comb P h z x = ∑ n ∈ E, z^n * lit P (x-n*h) := by
  let H := (line_local 0 hh _ (hw.sub hb)).preimage (line_injective 0 hh).injOn
  refine ⟨H.toFinset,fun x hx => finsum_eq_sum_of_support_subset _ ?_⟩
  intro n hn
  have hn' : x-n*h ∈ P := by
    rw [← lit_support P]
    exact right_ne_zero_of_mul hn
  apply H.mem_toFinset.mpr
  exact ⟨mem_range_self _,x,hx,x-n*h,hn',by simp⟩

theorem comb_palette (hb : Bornology.IsBounded P) (hh : h ≠ 0) (z : ℂ) :
    Palette (comb P h z) := by
  intro W hw
  obtain ⟨E,hE⟩ := comb_window hb hh z hw
  apply (E.powerset.finite_toSet.image (fun T : Finset ℤ => ∑ n ∈ T, z^n)).subset
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨E.filter (fun n => x-n*h ∈ P),Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
  simp only [hE x hx,Finset.sum_filter,lit,mul_ite,mul_one,mul_zero]

theorem comb_measurable (hm : MeasurableSet P) (hb : Bornology.IsBounded P)
    (hh : h ≠ 0) (z : ℂ) : Measurable (comb P h z) := by
  let W := fun n : ℕ => closedBall (0:ℝ) n
  choose E hE using fun n => comb_window hb hh z (W := W n) isBounded_closedBall
  let G := fun n x => ∑ k ∈ E n, z^k * lit P (x-k*h)
  have hG (n) : Measurable (G n) := by
    apply Finset.measurable_fun_sum
    intro k _
    exact measurable_const.mul (Measurable.ite (hm.preimage (measurable_id.sub_const _))
      measurable_const measurable_const)
  intro S hs
  have eq : comb P h z ⁻¹' S = ⋃ n, W n ∩ G n ⁻¹' S := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_gt (dist x 0)
      refine mem_iUnion.mpr ⟨n,hn.le,?_⟩
      change G n x ∈ S
      exact mem_of_eq_of_mem (hE n x hn.le).symm hx
    intro hx
    obtain ⟨n,hn,hn'⟩ := mem_iUnion.mp hx
    change comb P h z x ∈ S
    exact mem_of_eq_of_mem (hE n x hn) hn'
  rw [eq]
  exact MeasurableSet.iUnion fun n => isClosed_closedBall.measurableSet.inter (hG n hs)

end PlanarTiling.Frequency
