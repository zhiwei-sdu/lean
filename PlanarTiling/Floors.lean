import PlanarTiling.Geometry

/-! Formula (2.1), including half-open endpoints. No exceptional set of
heights is needed. All residues below are Euclidean, even at negative
values of the shifted floor. -/
noncomputable section
open Set
namespace PlanarTiling
open Masks

def floorRule (t : Bool) (n : ℕ) (y : ℝ) : Prop :=
  0 ≤ y ∧ y < 1 ∧
  ⌊(D:ℝ)*y⌋ ≡ (parityDigit n:ℤ) [ZMOD 2] ∧
  ⌊(D:ℝ)*(y-beta*n)⌋ ≡ (smallDigit t n:ℤ) [ZMOD (k:ℤ)]

private theorem two_digits {a b : ℤ} (p : a ≡ b [ZMOD 2])
    (q : a ≡ b [ZMOD (k:ℤ)]) : a ≡ b [ZMOD (D:ℤ)] :=
  (Int.modEq_and_modEq_iff_modEq_mul (m := 2) (n := (k:ℤ)) (by decide)).mp ⟨p,q⟩

private theorem mod_bounds {a b : ℤ} (ha : 0 ≤ a ∧ a < D)
    (hb : 0 ≤ b ∧ b < D) (e : a ≡ b [ZMOD (D:ℤ)]) : a = b :=
  (Int.emod_eq_of_lt ha.1 ha.2).symm.trans (Eq.trans e (Int.emod_eq_of_lt hb.1 hb.2))

private theorem basic_mod (t : Bool) (n : ℕ) :
    (cell t n:ℤ) ≡ (parityDigit n:ℤ) [ZMOD 2] ∧
    (cell t n:ℤ) ≡ (smallDigit t n:ℤ) [ZMOD (k:ℤ)] := by
  obtain ⟨_,p,q⟩ := cell_crt t n
  constructor
  · change (cell t n:ℤ) % (↑(2:ℕ)) = _
    rw [← Int.natCast_emod,p]
    exact (Int.emod_eq_of_lt (by omega) (by unfold parityDigit; split <;> omega)).symm
  · unfold Int.ModEq
    rw [← Int.natCast_emod,q]
    exact (Int.emod_eq_of_lt (by omega) (by
      have h : smallDigit t n < k := q ▸ Nat.mod_lt _ (show 0 < k by decide)
      omega)).symm

private theorem shifted_mod (t : Bool) (n : ℕ) :
    (cell' t n:ℤ) ≡ (parityDigit n:ℤ) [ZMOD 2] ∧
    (cell' t n:ℤ) ≡ (smallDigit t n:ℤ)+1 [ZMOD (k:ℤ)] := by
  obtain ⟨_,p,q⟩ := cell_prime_crt t n
  constructor
  · change (cell' t n:ℤ) % (↑(2:ℕ)) = _
    rw [← Int.natCast_emod,p]
    exact (Int.emod_eq_of_lt (by omega) (by unfold parityDigit; split <;> omega)).symm
  · unfold Int.ModEq
    rw [← Int.natCast_emod,q,Int.natCast_emod,Int.natCast_add,Int.natCast_one]

private theorem scaled_floor (y : ℝ) {c : ℕ} :
    ⌊(D:ℝ)*y⌋ = (c:ℤ) ↔ (c:ℝ)/D ≤ y ∧ y < ((c:ℝ)+1)/D := by
  rw [Int.floor_eq_iff, Int.cast_natCast, div_le_iff₀ D_pos, lt_div_iff₀ D_pos, mul_comm y]

theorem floor_iff (t : Bool) (n : ℕ) (hn : n ≤ N) (y : ℝ) :
    floorRule t n y ↔ y ∈ sectionSet t n := by
  have u := offset_range n hn
  have d := D_pos
  have h0 := (cell_crt t n).1
  have h1 := (cell_prime_crt t n).1
  obtain ⟨p,q⟩ := basic_mod t n
  obtain ⟨p',q'⟩ := shifted_mod t n
  have last (c : ℕ) (hc : c < D) : ((c:ℝ)+1)/D ≤ 1 := by
    rw [div_le_iff₀ d,one_mul]
    exact_mod_cast hc
  constructor
  · rintro ⟨yl,yu,hp,hq⟩
    let a := ⌊(D:ℝ)*y⌋
    have ha : 0 ≤ a ∧ a < (D:ℤ) := by
      refine ⟨Int.floor_nonneg.mpr (mul_nonneg d.le yl), ?_⟩
      apply Int.floor_lt.mpr
      rw [Int.cast_natCast]
      simpa using mul_lt_mul_of_pos_left yu d
    let c := a.toNat
    have ac : a = (c:ℤ) := (Int.toNat_of_nonneg ha.1).symm
    have hs := (scaled_floor y).mp ac
    by_cases e : (c:ℝ)/D + beta*n ≤ y
    · have h : ⌊(D:ℝ)*(y-beta*n)⌋ = (c:ℤ) :=
        (scaled_floor _).mpr ⟨by linarith, by linarith⟩
      rw [h,← ac] at hq
      have he := mod_bounds ha (b := cell t n) ⟨by omega,by omega⟩
        (two_digits (hp.trans p.symm) (hq.trans q.symm))
      have ec : c = cell t n := Int.ofNat_inj.mp (ac.symm.trans he)
      left
      rw [← ec]
      exact ⟨e,hs.2⟩
    · have h : ⌊(D:ℝ)*(y-beta*n)⌋ = (c:ℤ)-1 := by
        rw [Int.floor_eq_iff,Int.cast_sub,Int.cast_natCast,Int.cast_one,mul_comm,
          ← div_le_iff₀ d,← lt_div_iff₀ d,sub_add_cancel,sub_div]
        constructor <;> linarith
      rw [h,← ac] at hq
      have hs' : a ≡ (smallDigit t n:ℤ)+1 [ZMOD (k:ℤ)] := by
        simpa using hq.add_right 1
      have he := mod_bounds ha (b := cell' t n) ⟨by omega,by omega⟩
        (two_digits (hp.trans p'.symm) (hs'.trans q'.symm))
      have ec : c = cell' t n := Int.ofNat_inj.mp (ac.symm.trans he)
      right
      rw [← ec]
      exact ⟨hs.1,lt_of_not_ge e⟩
  · rintro (h|h)
    · obtain ⟨hl,hu⟩ := h
      have ea := (scaled_floor y (c := cell t n)).mpr ⟨by linarith,hu⟩
      have eb := (scaled_floor (y-beta*n) (c := cell t n)).mpr ⟨by linarith,by linarith⟩
      have nn : 0 ≤ (cell t n:ℝ)/D := by positivity
      unfold floorRule
      rw [ea,eb]
      exact ⟨by linarith,lt_of_lt_of_le hu (last _ h0),p,q⟩
    · obtain ⟨hl,hu⟩ := h
      have hlt : y < ((cell' t n:ℝ)+1)/D := by rw [add_div]; linarith
      have ea := (scaled_floor y).mpr ⟨hl,hlt⟩
      have eb : ⌊(D:ℝ)*(y-beta*n)⌋ = (cell' t n:ℤ)-1 := by
        rw [Int.floor_eq_iff,Int.cast_sub,Int.cast_natCast,Int.cast_one,mul_comm,
          ← div_le_iff₀ d,← lt_div_iff₀ d,sub_add_cancel,sub_div]
        constructor <;> linarith
      unfold floorRule
      rw [ea,eb]
      refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) D_pos.le) hl,
        lt_of_lt_of_le hlt (last _ h1),p',?_⟩
      have hh := q'.sub_right 1
      rw [add_sub_cancel_right] at hh
      exact hh

end PlanarTiling
