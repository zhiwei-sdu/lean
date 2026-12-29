import PlanarTiling.WindowUnique
import Mathlib.Analysis.Complex.Basic

/-! Finite convolution against a locally finite list of complex
weights. Translations commute with convolution pointwise. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Metric Filter Topology MeasureTheory
open scoped Pointwise
variable {g f w v : ℝ → ℂ} {S D : Set ℝ} {a b R t σ δ x y : ℝ} {c u : ℂ}

def sum (g w : ℝ → ℂ) (x : ℝ) : ℂ := ∑ᶠ a, w a * g (x-a)

def Constant (g w : ℝ → ℂ) (c : ℂ) : Prop := ∀ᵐ x ∂volume, sum g w x = c

theorem finite_sum (hb : Bornology.IsBounded (support g))
    (hl : LocFinite (support w)) (x : ℝ) :
    (support fun a => w a * g (x-a)).Finite := by
  apply (hl _ ((finite_singleton x).isBounded.sub hb)).subset
  intro a ha
  exact ⟨left_ne_zero_of_mul ha,x,mem_singleton _,x-a,right_ne_zero_of_mul ha,sub_sub_cancel _ _⟩

theorem sum_sub (hb : Bornology.IsBounded (support g))
    (hw : LocFinite (support w)) (hv : LocFinite (support v)) (x : ℝ) :
    sum g (w-v) x = sum g w x - sum g v x := by
  simp only [sum,Pi.sub_apply,sub_mul]
  exact finsum_sub_distrib (finite_sum hb hw x) (finite_sum hb hv x)

theorem sum_shift (g w : ℝ → ℂ) (x t : ℝ) :
    sum g (fun a => w (a+t)) x = sum g w (x+t) := by
  refine finsum_eq_of_bijective _ (Equiv.addRight t).bijective (fun a => ?_)
  simp

theorem Constant.shift (h : Constant g w c) (t : ℝ) :
    Constant g (fun b => w (b+t)) c := by
  filter_upwards [(measurePreserving_sub_right volume (-t)).quasiMeasurePreserving.ae h]
    with x hx
  rw [sum_shift]
  rwa [sub_neg_eq_add] at hx

theorem Constant.sub (h : Constant g w c) (h' : Constant g v u)
    (hb : Bornology.IsBounded (support g)) (hw : LocFinite (support w))
    (hv : LocFinite (support v)) : Constant g (w-v) (c-u) := by
  filter_upwards [h,h'] with x hx hx'
  rw [sum_sub hb hw hv,hx,hx']

theorem subtract_local (hw : LocFinite (support w)) (hv : LocFinite (support v)) :
    LocFinite (support (w-v)) := by
  apply (hw.union hv).mono
  intro x hx
  by_contra hn
  rw [mem_union,not_or] at hn
  apply hx
  rw [Pi.sub_apply,notMem_support.mp hn.1,notMem_support.mp hn.2,sub_zero]

theorem shifted_support (w : ℝ → ℂ) (t : ℝ) :
    support (fun x => w (x+t)) = (fun x => x + -t) '' support w := by
  ext x
  simp only [mem_support,mem_image]
  exact ⟨fun h => ⟨x+t,h,by abel⟩,by rintro ⟨a,ha,rfl⟩; simpa only [neg_add_cancel_right] using ha⟩

theorem shift_local (hw : LocFinite (support w)) (t : ℝ) :
    LocFinite (support (fun x => w (x+t))) := by
  rw [shifted_support]
  apply (hw.add_finite (finite_singleton (-t))).mono
  rintro _ ⟨y,hy,rfl⟩
  exact add_mem_add hy (mem_singleton _)

end PlanarTiling.Frequency
