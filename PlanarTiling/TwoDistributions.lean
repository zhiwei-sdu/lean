import PlanarTiling.DistributionIdentity
import PlanarTiling.LimitRay

/-! Appendix A.1 for two distributions. The shifts can approach each
other at an arbitrary rate. The same nonzero real direction works on
the entire open set. -/
noncomputable section
namespace PlanarTiling.Distribution
open Set Function Metric Filter Topology
open scoped ContDiff Pointwise
variable {U K H : Region} {v w : Plane} {f g : Plane → ℂ}
variable {T : Dual U} {m : ℕ} {B C : ℝ}
open Shift
variable {d : ℕ → Plane}

theorem unit_bound (T : Dual U) (hf : f ∈ tests U) (hv : v ≠ 0)
    (he : pair T (trans v f) = pair T f)
    (ha : ‖pair T (trans v f) - pair T f - pair T (partialD v f)‖ ≤ B * ‖v‖^2) :
    ‖pair T (partialD (unitStep v) f)‖ ≤ B * ‖v‖ := by
  have eq : partialD (unitStep v) f = ((‖v‖⁻¹:ℝ):ℂ) • partialD v f := by
    funext x
    simp only [unitStep,partialD,map_smul,Pi.smul_apply,Complex.real_smul,smul_eq_mul]
  rw [he,sub_self,zero_sub,norm_neg] at ha
  have hm : partialD v f ∈ tests U := derivative_test ⟨f,hf⟩ _
  rw [eq,pair_scale T hm,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ ‖v‖⁻¹)).trans_eq ?_
  have hp := norm_ne_zero_iff.mpr hv
  field_simp

theorem small_periods (ho : IsOpen U) (hr : Regular T)
    (hd : Tendsto d atTop (𝓝 0)) (hn : ∀ n, d n ≠ 0)
    (he : ∀ f ∈ tests U, ∀ᶠ n in atTop, pair T (trans (d n) f) = pair T f) :
    ∃ v : Plane, ‖v‖ = 1 ∧ derivative U v T = 0 := by
  obtain ⟨v,hv,hl⟩ := unitLimit d hn
  refine ⟨v,hv,?_⟩
  apply LinearMap.ext
  intro φ
  obtain ⟨A,_,ha⟩ := pair_expansion ho hr φ.property
  have ht : Tendsto (fun n => A * ‖d n‖) atTop (𝓝 0) := by simpa using hd.norm.const_mul A
  have hb : ∀ᶠ n in atTop, ‖pair T (partialD (unitStep (d n)) φ.val)‖ ≤ A * ‖d n‖ := by
    filter_upwards [he _ φ.property,hd.eventually ha] with n hne ha'
    exact unit_bound T φ.property (hn n) hne ha'
  have h0 := tendsto_nhds_unique (((pair_dir_continuous T φ.property).tendsto v).comp hl)
    ((squeeze_zero_norm' hb ht).mono_left tailU_le)
  rw [derivative_apply,LinearMap.zero_apply]
  have he' : T (testD U v φ) = 0 := (pair_eq T (derivative_test φ v)).symm.trans h0
  rw [he',neg_zero]

theorem lemmaA1_two {F : Bool → Dual U} {h : ℕ → Bool → Plane}
    (ho : IsOpen U) (hr : ∀ i, Regular (F i)) (hs : Shrink h)
    (hi : ∀ n, Injective (h n)) (he : LocalZero F h) :
    ∃ v : Plane, ‖v‖ = 1 ∧ ∀ i, derivative U v (F i) = 0 := by
  have hsum := he.balance ho hs hr
  rw [Fintype.sum_bool] at hsum
  have ht : F false = -F true := eq_neg_of_add_eq_zero_right hsum
  let d := fun n => h n true - h n false
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [sub_zero] using (hs true).sub (hs false)
  have hn (n : ℕ) : d n ≠ 0 := sub_ne_zero.mpr ((hi n).ne (by decide))
  have hw := he.subtract ho (hs false)
  have hp (f) (hf : f ∈ tests U) : ∀ᶠ n in atTop,
      pair (F true) (trans (d n) f) = pair (F true) f := by
    filter_upwards [hw.test hf] with n hn'
    rw [Fintype.sum_bool,sub_self,trans_zero,ht,pair_eq _ hf,LinearMap.neg_apply] at hn'
    rw [pair_eq _ hf]
    exact sub_eq_zero.mp hn'
  obtain ⟨v,hv,hz⟩ := small_periods ho (hr true) hd hn hp
  refine ⟨v,hv,?_⟩
  rintro (_ | _)
  · rw [ht,map_neg,hz,neg_zero]
  exact hz

end PlanarTiling.Distribution
