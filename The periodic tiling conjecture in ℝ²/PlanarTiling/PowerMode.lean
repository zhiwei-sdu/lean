import PlanarTiling.CosetContainment

/-! Two-sided bounded exponential solutions and exclusion of Jordan chains
for translation on a finite-dimensional space of bounded signals. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Metric Filter Topology MeasureTheory
open scoped Pointwise
variable {g f w v : ℝ → ℂ} {S D : Set ℝ} {a b R t σ δ x y : ℝ} {c u : ℂ}
open Module
variable {L M : ℝ}

def Mode (w : Signal) (t : ℝ) (c : ℂ) := ∀ x, w (x+t) = c * w x

theorem Mode.nz (h : Mode w t c) (hw : w ≠ 0) : c ≠ 0 := by
  rintro rfl
  apply hw
  funext x
  simpa only [sub_add_cancel,zero_mul] using h (x-t)

theorem Mode.orbit (h : Mode w t c) (hc : c ≠ 0) (x : ℝ) (n : ℤ) :
    w (x+n*t) = c^n * w x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add,Int.cast_one,add_mul,one_mul,← add_assoc,h,ih,zpow_add₀ hc,zpow_one]
    ring
  | pred n ih =>
    rw [Int.cast_sub,Int.cast_one,sub_mul,one_mul,← add_sub_assoc,zpow_sub₀ hc,zpow_one]
    apply mul_left_cancel₀ hc
    rw [← h,sub_add_cancel,ih]
    field_simp

theorem Mode.norm_one (h : Mode w t c) (hw : w ≠ 0) (hb : Controlled w) :
    ‖c‖ = 1 := by
  obtain ⟨C,hC⟩ := hb
  obtain ⟨x,hx⟩ : ∃ x, w x ≠ 0 := not_forall.mp (fun he => hw (funext he))
  have h₀ := norm_pos_iff.mpr hx
  have hn := h.nz hw
  have he (n : ℤ) : ‖c‖ ^ n ≤ C/‖w x‖ := by
    rw [le_div_iff₀ h₀,← norm_zpow,← norm_mul,← h.orbit hn]
    exact hC _
  rcases lt_trichotomy ‖c‖ 1 with hl|hl|hl
  · obtain ⟨n,hgt⟩ := pow_unbounded_of_one_lt (C/‖w x‖) ((one_lt_inv₀ (norm_pos_iff.mpr hn)).mpr hl)
    exact (hgt.not_ge (by simpa only [zpow_neg,zpow_natCast,inv_pow] using he (-(n:ℤ)))).elim
  · exact hl
  obtain ⟨n,hgt⟩ := pow_unbounded_of_one_lt (C/‖w x‖) hl
  exact (hgt.not_ge (by simpa only [zpow_natCast] using he n)).elim

theorem no_chain (hv : Controlled v) (hw : Controlled w)
    (h : Mode w t c) (he : ∀ x, v (x+t) = c*v x + w x) : w = 0 := by
  by_contra hn
  obtain ⟨x,hx⟩ : ∃ x, w x ≠ 0 := not_forall.mp (fun h' => hn (funext h'))
  obtain ⟨C,hC⟩ := hv
  have hc := h.norm_one hn hw
  have hi (n : ℕ) :
      c*v (x+n*t) = c^n * (c*v x + (n:ℂ)*w x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,Nat.cast_succ,add_mul,one_mul,← add_assoc,he,ih]
      have hz : w (x+n*t) = c^n * w x := by simpa using h.orbit (h.nz hn) x n
      rw [hz,pow_succ]
      ring
  have hp := norm_pos_iff.mpr hx
  obtain ⟨n,hn'⟩ := exists_nat_gt ((C + ‖v x‖)/‖w x‖)
  have hd := norm_sub_le (c*v x + (n:ℂ)*w x) (c*v x)
  rw [add_sub_cancel_left,norm_mul,Complex.norm_natCast,norm_mul c,hc,one_mul] at hd
  have hu := congrArg norm (hi n)
  rw [norm_mul,norm_mul (c^n),norm_pow,hc,one_pow,one_mul,one_mul] at hu
  exact (not_le_of_gt ((div_lt_iff₀ hp).mp hn')) (hd.trans (add_le_add_right
    (hu.symm.le.trans (hC _)) _))

end PlanarTiling.Frequency
