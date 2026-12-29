import PlanarTiling.ComplexWindow

/-! Interval uniqueness on the line. A first nonzero weight outside
a long enough gap would be the unique contributor on a set of
positive measure near an essential endpoint of the kernel. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Metric Filter Topology MeasureTheory
open scoped Pointwise
variable {g f w v : ℝ → ℂ} {S D : Set ℝ} {a b R t σ δ x y : ℝ} {c u : ℂ}

def Kernel (g : ℝ → ℂ) (R : ℝ) : Prop :=
  0 < R ∧ support g ⊆ ball 0 R ∧ ∃ᵐ x ∂volume, g x ≠ 0

theorem Kernel.bdd (h : Kernel g R) : Bornology.IsBounded (support g) :=
  isBounded_ball.subset h.2.1

theorem Kernel.bound (h : Kernel g R) {x : ℝ} (hx : g x ≠ 0) : |x| < R := by
  simpa only [mem_ball,Real.dist_eq,sub_zero] using h.2.1 hx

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
  obtain ⟨b,hb,hb',δ,hδ,he'⟩ := LinearWindow.first_atom hl hs (a := a) ha ha'
  let D := (fun z => z-b) '' {z ∈ S | z ≠ b ∧ 2*R < σ*z}
  have hc : D.Countable := (hl.countable.mono (fun _ h => h.1)).image _
  have hd : ∀ d ∈ D, δ ≤ σ*d := by
    rintro _ ⟨z,⟨hz,hne,ht⟩,rfl⟩
    exact he' _ hz hne ht
  have hp := LinearWindow.first_live hg.bdd hg.2.2 σ hδ hc hd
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
      rw [LinearWindow.oriented hs]
      exact lt_of_not_ge fun h' => h (hz _ h')
    linarith [(lt_abs.mp ht'').resolve_left ht]
  apply mul_eq_zero_of_right
  by_contra hh
  have h₂ := hg.bound hh
  have h₃ := hg.bound hx
  have h₄ := hg.1
  rw [← LinearWindow.oriented hs] at h₂ h₃
  rw [abs_lt,mul_sub,mul_sub] at h₂
  rw [abs_lt] at h₃
  linarith

theorem no_hole (hg : Kernel g R) (hw : LocFinite (support w))
    {c : ℂ} (h : Constant g w c) (hn : w ≠ 0) (x : ℝ) :
    ∃ a ∈ support w, |a-x| ≤ 2*R := by
  by_contra! he
  have hz (z : ℝ) (h' : |z| ≤ 2*R) : w (z+x) = 0 := by
    by_contra hne
    have hh := he (z+x) hne
    rw [add_sub_cancel_right] at hh
    exact hh.not_ge h'
  have h₀ := h.shift x
  obtain ⟨y,hy,hy'⟩ := ((frequently_ae_iff.mpr
    (measure_ball_pos volume (0:ℝ) hg.1).ne').and_eventually h₀).exists
  have hy'' : |y| < R := by simpa only [mem_ball,Real.dist_eq,sub_zero] using hy
  have hc : c = 0 := by
    rw [← hy',sum]
    apply finsum_eq_zero_of_forall_eq_zero
    intro z
    by_cases h' : g (y-z) = 0
    · rw [h',mul_zero]
    have ht := hg.bound h'
    rw [abs_lt] at ht hy''
    rw [hz z (by rw [abs_le]; constructor <;> linarith),zero_mul]
  rw [hc] at h₀
  have ht := interval_zero hg (shift_local hw x) h₀ hz
  apply hn
  funext y
  simpa only [sub_add_cancel,Pi.zero_apply] using congrFun ht (y-x)

theorem uniform_centres (hg : Kernel g R) (hw : LocFinite (support w))
    {c : ℂ} (h : Constant g w c) (hn : w ≠ 0) (N : ℕ) :
    ∃ f : Fin (N+1) → ℝ, Injective f ∧ (∀ i, f i ∈ support w) ∧
      ∀ i, |f i| ≤ N*(5*R)+2*R := by
  choose f hf he using fun i : Fin (N+1) => no_hole hg hw h hn ((i.val:ℝ)*(5*R))
  have hR := hg.1
  have hl {i j : Fin (N+1)} (hij : i < j) : f i < f j := by
    have hh : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    linarith [(abs_le.mp (he i)).2,(abs_le.mp (he j)).1,mul_le_mul_of_nonneg_right hh
      (show 0 ≤ 5*R by positivity)]
  refine ⟨f,fun i j e => ?_,hf,?_⟩
  · rcases lt_trichotomy i j with h'|h'|h'
    · exact ((hl h').ne e).elim
    · exact h'
    exact ((hl h').ne e.symm).elim
  intro i
  have hh : (i.val:ℝ) ≤ N := by exact_mod_cast (show i.val ≤ N from Nat.le_of_lt_succ i.isLt)
  have hi := abs_le.mp (he i)
  rw [abs_le]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) i.val]

end PlanarTiling.Frequency
