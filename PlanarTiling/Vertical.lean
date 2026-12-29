import PlanarTiling.Floors

/-! Solving for the integer q in the height coordinate of (6.1). -/

noncomputable section
namespace PlanarTiling.Construction
open Masks

theorem shift_floor (w : ℝ) (q : ℤ) :
    ⌊(D:ℝ) * (w - (q:ℝ)/D)⌋ = ⌊(D:ℝ)*w⌋ - q := by
  rw [mul_sub,mul_div_cancel₀ _ D_pos.ne',Int.floor_sub_intCast]

theorem height_window (w : ℝ) (q : ℤ) :
    (0 ≤ w - (q:ℝ)/D ∧ w - (q:ℝ)/D < 1) ↔
      0 ≤ ⌊(D:ℝ)*w⌋ - q ∧ ⌊(D:ℝ)*w⌋ - q < (D:ℤ) := by
  rw [← shift_floor, Int.floor_nonneg, Int.floor_lt, Int.cast_natCast,
      mul_nonneg_iff_of_pos_left D_pos, mul_lt_iff_lt_one_right D_pos]

theorem solve_digits (u p z : ℤ) :
    ∃! q : ℤ, (0 ≤ u-q ∧ u-q < (D:ℤ)) ∧
        q ≡ p [ZMOD 2] ∧ q ≡ z [ZMOD (k:ℤ)] := by
  let q₀ : ℤ := z + (p-z)*k
  let q := u - (u-q₀) % (D:ℤ)
  have hD : 0 < (D:ℤ) := by decide
  have hq : (0 ≤ u-q ∧ u-q < (D:ℤ)) := by
    unfold q
    rw [sub_sub_cancel]
    exact ⟨Int.emod_nonneg _ hD.ne',Int.emod_lt_of_pos _ hD⟩
  have he : q ≡ q₀ [ZMOD (D:ℤ)] := by
    simpa only [sub_sub_cancel] using (Int.mod_modEq (u-q₀) (D:ℤ)).sub_left u
  have hp : q ≡ p [ZMOD 2] := by
    have hk : (k:ℤ) ≡ 1 [ZMOD 2] := by decide
    have a := he.of_dvd (show (2:ℤ) ∣ (D:ℤ) by decide)
    exact a.trans (by simpa [q₀] using (hk.mul_left (p-z)).add_left z)
  have hz : q ≡ z [ZMOD (k:ℤ)] := by
    have hk : (k:ℤ) ≡ 0 [ZMOD (k:ℤ)] := by decide
    have a := he.of_dvd (show (k:ℤ) ∣ (D:ℤ) by decide)
    exact a.trans (by simpa [q₀] using (hk.mul_left (p-z)).add_left z)
  refine ⟨q, ⟨hq,hp,hz⟩,?_⟩
  rintro r ⟨hr,rp,rz⟩
  have a : r ≡ q [ZMOD (D:ℤ)] :=
    (Int.modEq_and_modEq_iff_modEq_mul (m := 2) (n := (k:ℤ)) (by decide)).mp
      ⟨rp.trans hp.symm,rz.trans hz.symm⟩
  have b : (u-r)%(D:ℤ) = (u-q)%(D:ℤ) := a.sub_left u
  rw [Int.emod_eq_of_lt hr.1 hr.2, Int.emod_eq_of_lt hq.1 hq.2] at b
  omega

theorem turn_sub {m a b c : ℤ} :
    a - b ≡ c [ZMOD m] ↔ b ≡ a-c [ZMOD m] := by
  constructor
  · intro h
    simpa using h.sub_left a
  · intro h
    simpa using h.sub_left a

theorem section_q (t : Bool) (n : ℕ) (hn : n ≤ N) (w : ℝ) (q : ℤ) :
    w - (q:ℝ)/D ∈ sectionSet t n ↔
      (0 ≤ ⌊(D:ℝ)*w⌋-q ∧ ⌊(D:ℝ)*w⌋-q < (D:ℤ)) ∧
      q ≡ ⌊(D:ℝ)*w⌋ - (parityDigit n:ℤ) [ZMOD 2] ∧
      q ≡ ⌊(D:ℝ)*(w-beta*n)⌋ - (smallDigit t n:ℤ) [ZMOD (k:ℤ)] := by
  rw [← floor_iff t n hn, floorRule, ← and_assoc, height_window, shift_floor,
      sub_right_comm w ((q:ℝ)/D) (beta*n), shift_floor, turn_sub, turn_sub]

theorem unique_vertical (t : Bool) (n : ℕ) (hn : n ≤ N) (w : ℝ) :
    ∃! q : ℤ, w - (q:ℝ)/D ∈ sectionSet t n := by
  simp only [section_q t n hn]
  exact solve_digits _ _ _

theorem height_residue (y : ℝ) (t : Bool) {m : ℤ} (hm : m ∣ (D : ℤ)) :
    ⌊(D:ℝ)*(y-height t)⌋ ≡ ⌊(D:ℝ)*y⌋ [ZMOD m] := by
  cases t
  · simp [height]
  · have he : ⌊(D:ℝ)*(y-height true)⌋ = ⌊(D:ℝ)*y⌋ - (D:ℤ) := by
      simp only [height,if_true,mul_sub,mul_one]
      exact_mod_cast Int.floor_sub_intCast ((D:ℝ)*y) (D:ℤ)
    rw [he,Int.modEq_iff_dvd,sub_sub_cancel]
    exact hm

end PlanarTiling.Construction
