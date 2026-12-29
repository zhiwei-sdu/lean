import PlanarTiling.WindowSum

/-! Interval uniqueness on the line. A first nonzero weight outside
a long enough gap would be the unique contributor on a set of
positive measure near an essential endpoint of the kernel. -/
noncomputable section
namespace PlanarTiling.LinearWindow
open Set Function Metric Filter Topology MeasureTheory
open scoped Pointwise
variable {g f w v : ℝ → ℝ} {S D : Set ℝ} {a b R t σ δ : ℝ}

def Kernel (g : ℝ → ℝ) (R : ℝ) : Prop :=
  0 < R ∧ support g ⊆ ball 0 R ∧ ∃ᵐ x ∂volume, g x ≠ 0

theorem Kernel.bdd (h : Kernel g R) : Bornology.IsBounded (support g) :=
  isBounded_ball.subset h.2.1

theorem Kernel.bound (h : Kernel g R) {x : ℝ} (hx : g x ≠ 0) : |x| < R := by
  simpa only [mem_ball,Real.dist_eq,sub_zero] using h.2.1 hx

theorem first_atom (hl : LocFinite S) (hs : |σ| = 1) (ha : a ∈ S)
    (ha' : R < σ*a) :
    ∃ b ∈ S, R < σ*b ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ S, z ≠ b → R < σ*z → δ ≤ σ*(z-b) := by
  let D := (fun z => σ*z) '' S
  have hd : LocFinite D := scaled_local hs hl
  obtain ⟨_,⟨b,hb,rfl⟩,hb',he⟩ := hd.first_above (mem_image_of_mem _ ha) ha'
  obtain ⟨δ,hδ,hgap⟩ := hd.right_gap (σ*b)
  refine ⟨b,hb,hb',δ,hδ,?_⟩
  intro z hz hn hz'
  have hs' : σ ≠ 0 := fun h => by simp [h] at hs
  have ht := lt_of_le_of_ne (he _ (mem_image_of_mem _ hz) hz')
    (fun e => hn (mul_left_cancel₀ hs' e).symm)
  rw [mul_sub]
  linarith [hgap _ (mem_image_of_mem _ hz) ht]

theorem interval_zero (hg : Kernel g R) (hl : LocFinite (support w))
    (he : Constant g w 0) (hz : ∀ x, |x| ≤ 2*R → w x = 0) : w = 0 := by
  funext a
  change w a = 0
  by_contra ha
  let S := support w
  have h₁ : 2*R < |a| := lt_of_not_ge (fun h => ha (hz a h))
  obtain ⟨σ,hs,ha'⟩ : ∃ σ : ℝ, |σ| = 1 ∧ 2*R < σ*a := by
    rcases le_total 0 a with h|h
    · exact ⟨1,abs_one,by simpa only [one_mul,abs_of_nonneg h] using h₁⟩
    exact ⟨-1,by norm_num,by simpa only [neg_one_mul,abs_of_nonpos h] using h₁⟩
  obtain ⟨b,hb,hb',δ,hδ,he'⟩ := first_atom hl hs (a := a) ha ha'
  let D := (fun z => z-b) '' {z ∈ S | z ≠ b ∧ 2*R < σ*z}
  have hc : D.Countable := (hl.countable.mono (fun _ h => h.1)).image _
  have hd : ∀ d ∈ D, δ ≤ σ*d := by
    rintro _ ⟨z,⟨hz,hne,ht⟩,rfl⟩
    exact he' _ hz hne ht
  have hp := first_live hg.bdd hg.2.2 σ hδ hc hd
  obtain ⟨x,⟨hx,hx'⟩,hx''⟩ := (hp.and_eventually
    ((measurePreserving_sub_right volume (-b)).quasiMeasurePreserving.ae he)).exists
  rw [sub_neg_eq_add,sum,finsum_eq_single _ b,add_sub_cancel_right] at hx''
  · exact (mul_ne_zero hb hx) hx''
  intro z hn
  by_cases h : w z = 0
  · rw [h,zero_mul]
  rw [show x+b-z = x-(z-b) by abel]
  by_cases ht : 2*R < σ*z
  · exact mul_eq_zero.mpr (Or.inr (not_not.mp
      (hx' _ (show z-b ∈ D from ⟨z,⟨h,hn,ht⟩,rfl⟩))))
  have ht' : σ*z < -(2*R) := by
    have ht'' : 2*R < |σ*z| := by
      rw [oriented hs]
      exact lt_of_not_ge fun h' => h (hz _ h')
    linarith [(lt_abs.mp ht'').resolve_left ht]
  apply mul_eq_zero_of_right
  by_contra hh
  have h₂ := hg.bound hh
  have h₃ := hg.bound hx
  have h₄ := hg.1
  rw [← oriented hs] at h₂ h₃
  rw [abs_lt,mul_sub,mul_sub] at h₂
  rw [abs_lt] at h₃
  linarith

end PlanarTiling.LinearWindow
