import PlanarTiling.RidgeSum
import PlanarTiling.Accumulation

/-! Use the same small window and the same directions for all colour
coordinates. Every other direction gives a distinct real slope when
slicing along a fixed direction. -/
noncomputable section
namespace PlanarTiling.Ray
open Set Filter Function Metric Topology MeasureTheory Shift

variable {I K : Type*}

structure Chart (p : Plane) (s : Finset I) (u : I → Plane) (F : K → Config) where
  c : K → ℤ
  Z : K → I → ℝ → ℤ
  hm : ∀ k i, Measurable (Z k i)
  hb : ∀ k i t, (Z k i t).natAbs ≤ 1
  norm : ∀ i, ‖u i‖ = 1
  simple : SimpleRays s u
  valid : NearAE volume p (fun x => Pure (fun k => F k x) ∧
    ∀ k, F k x = c k + ∑ i ∈ s, Z k i (det (u i) (x-p)))

variable {p : Plane} {s : Finset I} {u : I → Plane} {F : K → Config}

theorem chart_exists [Fintype K] [Fintype I]
    (hs : SimpleRays s u) (hu : ∀ i, ‖u i‖ = 1)
    (hm : ∀ k, Measurable (F k)) (hb : ∀ k, Binary (F k))
    (hp : NearAE volume p (fun x => Pure (fun k => F k x))) {r : ℝ} (hr : 0 < r)
    (hz : ∀ k, MixedZero volume p r s u (F k)) : Nonempty (Chart p s u F) := by
  choose w c Z hw hm' hb' he using fun k => ridge_sum hr hs hu (hm k) (hb k) (hz k)
  refine ⟨c,Z,hm',hb',hu,hs,hp.and ?_⟩
  rw [nearAE_iff]
  apply eventually_all.mpr
  intro k
  exact nearAE_iff.mp ⟨w k,hw k,he k⟩

def rate (e d : Plane) : ℝ := det e (dual d) / det e d

theorem rate_expression (p e d : Plane) (hd : det e d ≠ 0) (t y : ℝ) :
    det e (sample p d t y - p) = det e d * (y+rate e d*t) := by
  rw [sample,add_assoc,add_sub_cancel_left,det_add,det_smul,det_smul,rate]
  field_simp
  ring

theorem distinct_rate {e g d : Plane} (hd : d ≠ 0)
    (he : det e d ≠ 0) (hg : det g d ≠ 0) (hne : det e g ≠ 0) :
    rate e d ≠ rate g d := by
  intro h
  let q := dual d - rate e d • d
  have hq : q ≠ 0 := by
    have hu : det d q = 1 := by
      rw [show q = _ from rfl,det_sub,det_smul,det_self,dual_spec hd]
      ring
    intro hz
    simp [hz,det] at hu
  have h₁ : det e q = 0 := by
    unfold q
    rw [det_sub,det_smul,rate,div_mul_cancel₀ _ he,sub_self]
  have h₂ : det g q = 0 := by
    unfold q
    rw [h,det_sub,det_smul,rate,div_mul_cancel₀ _ hg,sub_self]
  have he' : e ≠ 0 := fun hz => he (by simp [hz,det])
  obtain ⟨a,ha⟩ := parallel he' h₁
  apply hne
  have hn : a ≠ 0 := by intro hz; simp [hz,hq.symm] at ha
  rw [← ha,det_smul] at h₂
  have hz := (mul_eq_zero.mp h₂).resolve_left hn
  exact (show det e g = -det g e by unfold det; ring).trans (by rw [hz,neg_zero])

end PlanarTiling.Ray
