import PlanarTiling.LinePairing

/-! A scalar Taylor bound for a finite differentiable chain. The
weighted sum is chosen so that all but the last derivative cancel. -/
noncomputable section
namespace PlanarTiling.Distribution
open Set Function Metric Filter Topology
open scoped ContDiff Pointwise
variable {U K H : Region} {v w : Plane} {f g : Plane → ℂ}
variable {T : Dual U} {m : ℕ} {B C : ℝ}
variable {F : ℕ → ℝ → ℂ} {t : ℝ}

def coef (n : ℕ) (t : ℝ) : ℝ := (1-t)^n / n.factorial

theorem coef_succ (n : ℕ) (t : ℝ) :
    HasDerivAt (coef (n+1)) (-coef n t) t := by
  have hh := (((hasDerivAt_id' t).const_sub 1).pow (n+1)).div_const ((n+1).factorial : ℝ)
  have he : ((↑(n+1:ℕ):ℝ) * (1-t)^(n+1-1) * -1) / ((n+1).factorial : ℝ) = -coef n t := by
    rw [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,coef]
    have hn : (↑(n+1:ℕ):ℝ) ≠ 0 := by positivity
    field_simp
  simpa only [Pi.pow_apply,he] using hh

def path (n : ℕ) (F : ℕ → ℝ → ℂ) (t : ℝ) :=
  ∑ k ∈ Finset.range (n+1), coef k t • F k t

theorem path_deriv (n : ℕ) (h : ∀ k, HasDerivAt (F k) (F (k+1) t) t) :
    HasDerivAt (path n F) (coef n t • F (n+1) t) t := by
  induction n with
  | zero =>
    have e : path 0 F = F 0 := by funext x; simp [path,coef]
    rw [e]
    simpa [coef] using h 0
  | succ n ih =>
    have he : path (n+1) F = path n F + (coef (n+1)) • F (n+1) := by
      funext x
      rw [path,Finset.sum_range_succ]
      rfl
    rw [he]
    have hh := ih.add ((coef_succ n t).smul (h (n+1)))
    rw [neg_smul,add_comm (coef (n+1) t • _),← add_assoc,add_neg_cancel,zero_add] at hh
    exact hh

theorem path_end (F : ℕ → ℝ → ℂ) (n : ℕ) : path n F 1 = F 0 1 := by
  rw [path,Finset.sum_eq_single 0]
  · simp [coef]
  · intro k _ hk
    simp [coef,zero_pow hk]
  simp

theorem chain_bound (n : ℕ)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, ∀ k, HasDerivAt (F k) (F (k+1) t) t)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ‖F (n+1) t‖ ≤ B) :
    ‖F 0 1 - ∑ k ∈ Finset.range (n+1), (1/(k.factorial:ℝ)) • F k 0‖ ≤ B := by
  have he (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ‖coef n x • F (n+1) x‖ ≤ B := by
    have hh : ‖coef n x‖ ≤ 1 := by
      rw [coef,Real.norm_eq_abs,abs_of_nonneg (by
        have h := sub_nonneg.mpr hx.2
        positivity),div_le_iff₀ (by positivity),one_mul]
      exact (pow_le_one₀ (sub_nonneg.mpr hx.2) (sub_le_self _ hx.1)).trans
        (by exact_mod_cast Nat.factorial_pos _)
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans (hb x hx)
  have ht := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (path_deriv n (hd t ht)).hasDerivWithinAt) he
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [path_end,sub_zero,norm_one,mul_one] at ht
  simpa only [path,coef,sub_zero,one_pow] using ht

end PlanarTiling.Distribution
