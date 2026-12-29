import PlanarTiling.WindowUnique

/-! A nonzero convolution solution has no long empty window.
Repeated windows of weights give genuine periods. -/
noncomputable section
namespace PlanarTiling.LinearWindow
open Set Function Metric Filter Topology MeasureTheory
open scoped Pointwise
variable {g f w v : ℝ → ℝ} {S D : Set ℝ} {a b R t σ δ : ℝ}

theorem patch_period (hg : Kernel g R) (hw : LocFinite (support w))
    {c : ℝ} (h : Constant g w c) (he : ∀ x, |x| ≤ 2*R → w (x+a) = w (x+b)) :
    Periodic w (a-b) := by
  have h₁ := shift_local hw a
  have h₂ := shift_local hw b
  have hd := (h.shift a).sub (h.shift b) hg.bdd h₁ h₂
  rw [sub_self] at hd
  have ez := interval_zero hg (subtract_local h₁ h₂) hd
    (fun x hx => sub_eq_zero.mpr (he x hx))
  intro y
  have e := congrFun (sub_eq_zero.mp ez) (y-b)
  simpa only [sub_add_cancel,show y-b+a = y+(a-b) by abel] using e

theorem no_hole (hg : Kernel g R) (hw : LocFinite (support w))
    {c : ℝ} (h : Constant g w c) (hn : w ≠ 0) (x : ℝ) :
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
    {c : ℝ} (h : Constant g w c) (hn : w ≠ 0) (N : ℕ) :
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

end PlanarTiling.LinearWindow
