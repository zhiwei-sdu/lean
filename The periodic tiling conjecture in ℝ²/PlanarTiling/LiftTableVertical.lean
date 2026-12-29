import PlanarTiling.CompactGeometry

/-! Each vertical section has exactly one translate through a given height
under translation by 1/D.  The two congruences of that translate determine
which of the two families of centers may use it. -/
noncomputable section
namespace PlanarTiling.LiftTable
open Set CompactMasks

def slope : ℝ := alpha / (4 * (k:ℝ) * D)
def phase (y b : ℝ) : ℤ := ⌊(D:ℝ) * (y - slope*b)⌋
def parity (n : ℕ) : ℤ := if n%4 = 0 then 1 else 0
def tag (t : Bool) (n : ℤ) : ℤ := if t then n else 0

/-- For the final column the fractional part below alpha belongs to the
upper piece, translated down by k + 1. -/
def special (z : ℝ) : ℤ :=
  if z < (⌊z⌋:ℝ) + alpha then ⌊z⌋ - ((k:ℤ)+1) else ⌊z⌋

theorem split_column (z : ℝ) (q : ℤ) :
    ((alpha ≤ z-q ∧ z-q < 1) ∨
      ((k:ℝ)+1 ≤ z-q ∧ z-q < (k:ℝ)+1+alpha)) ↔ q = special z := by
  have ha := alpha_range
  constructor
  · rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
    · have he : ⌊z⌋ = q := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      rw [special,he,if_neg (by linarith)]
    · have he : ⌊z⌋ = q + ((k:ℤ)+1) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      rw [special,he,if_pos (by push_cast; linarith), add_sub_cancel_right]
  · rintro rfl
    have h₁ := Int.floor_le z
    have h₂ := Int.lt_floor_add_one z
    unfold special
    split
    · right
      push_cast
      constructor <;> linarith
    · left
      constructor <;> linarith

theorem special_residues (z : ℝ) :
    special z ≡ ⌊z⌋ [ZMOD 2] ∧ special z ≡ ⌊z-alpha⌋ [ZMOD (k:ℤ)] := by
  have ha := alpha_range
  have h₁ := Int.floor_le z
  have h₂ := Int.lt_floor_add_one z
  unfold special
  split
  · have he : ⌊z-alpha⌋ = ⌊z⌋ - 1 := by
      rw [Int.floor_eq_iff,Int.cast_sub,Int.cast_one]
      constructor <;> linarith
    rw [he]
    unfold Int.ModEq k
    omega
  · have he : ⌊z-alpha⌋ = ⌊z⌋ := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
    rw [he]
    exact ⟨.refl _,.refl _⟩

theorem final_column (t : Bool) (y : ℝ) (q : ℤ) :
    y - (q:ℝ)/D ∈ vertical t N ↔ q = special ((D:ℝ)*y) := by
  rw [← split_column]
  simp only [vertical,lo,hi,cutLo,cutHi,if_true,mem_union,mem_Ico,
    div_le_iff₀ positive_D,lt_div_iff₀ positive_D]
  rw [sub_mul,div_mul_cancel₀ _ positive_D.ne',mul_comm y]

theorem other_column (t : Bool) (n : ℕ) (hn : n ≠ N) (y : ℝ) (q : ℤ) :
    y - (q:ℝ)/D ∈ vertical t n ↔ q = phase y (baseIndex n) - cellIndex t n := by
  simp only [vertical,lo,hi,if_neg hn,union_empty,mem_Ico]
  rw [eq_sub_iff_add_eq,eq_comm,phase,Int.floor_eq_iff,Int.cast_add,Int.cast_natCast]
  change (↑(cellIndex t n) / (D:ℝ) + shift n ≤ _ ∧ _ < _) ↔ _
  rw [← le_sub_iff_add_le,← sub_lt_iff_lt_add,div_le_iff₀ positive_D,lt_div_iff₀ positive_D]
  rw [sub_mul,sub_mul y,div_mul_cancel₀ _ positive_D.ne']
  unfold shift slope
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

def ValidBase (t : Bool) (b : ℕ) := if t then Base₁ b else Base₀ b
def ValidDigit (t : Bool) (d : ℕ) := d = 0 ∨ d = (if t then 2 else 1)

theorem index_iff (t : Bool) (n : ℕ) :
    n ∈ indices t ↔ ∃ b, ValidBase t b ∧ ∃ d, ValidDigit t d ∧ column b d = n := by
  cases t
  · exact mem₀ n
  · exact mem₁ n

theorem base_bounds {t : Bool} {b : ℕ} (h : ValidBase t b) : b < 4*k ∧ 4 ∣ b := by
  cases t
  · change Base₀ b at h
    exact ⟨h.1,h.2.1⟩
  · change Base₁ b at h
    exact ⟨h.1,h.2.1⟩

theorem recover_digit {t : Bool} {b d : ℕ} (hb : ValidBase t b) (hd : ValidDigit t d) :
    baseIndex (column b d) = b ∧ (column b d)%4 = d := by
  obtain ⟨h,k₄⟩ := base_bounds hb
  have h₂ : d ≤ 2 := by unfold ValidDigit at hd; split at hd <;> omega
  refine ⟨recover_base h k₄ h₂,?_⟩
  unfold column N k
  split <;> omega

theorem index_data {t : Bool} {n : ℕ} (hn : n ∈ indices t) :
    ValidBase t (baseIndex n) ∧ ValidDigit t (n%4) ∧ column (baseIndex n) (n%4) = n := by
  obtain ⟨b,hb,d,hd,rfl⟩ := (index_iff t n).mp hn
  obtain ⟨he,hf⟩ := recover_digit hb hd
  rw [he,hf]
  exact ⟨hb,hd,rfl⟩

/-- The shear coordinate of an ordinary column agrees with its base.
The last column has shear coordinate 4k instead of 0. -/
def shearBase (n : ℕ) : ℝ := (n:ℝ) - ((n%4:ℕ):ℝ)*k

theorem shear_ordinary {t : Bool} {n : ℕ} (hn : n ∈ indices t) (hne : n ≠ N) :
    shearBase n = (baseIndex n : ℝ) := by
  have he := (index_data hn).2.2
  unfold column at he
  split at he
  · exact (hne he.symm).elim
  have hf := congrArg (fun x : ℕ => (x:ℝ)) he
  push_cast at hf
  unfold shearBase
  linarith

theorem shear_final (y : ℝ) : phase y (shearBase N) = ⌊(D:ℝ)*y-alpha⌋ := by
  unfold phase
  congr 1
  norm_num [shearBase,N,k,D,slope]
  ring

theorem cell_mod (t : Bool) (n : ℕ) :
    (cellIndex t n:ℤ) ≡ parity n [ZMOD 2] ∧
    (cellIndex t n:ℤ) ≡ tag t n [ZMOD (k:ℤ)] := by
  obtain ⟨_,h₁,h₂⟩ := cell_rule t n
  constructor
  · change (cellIndex t n:ℤ) % (↑(2:ℕ)) = _
    rw [← Int.natCast_emod,h₁]
    unfold parity
    split <;> decide
  · unfold Int.ModEq
    rw [← Int.natCast_emod,h₂]
    cases t <;> simp [digit,tag,Int.natCast_emod]

theorem unique_vertical (t : Bool) (n : ℕ) (y : ℝ) :
    ∃! q : ℤ, y-(q:ℝ)/D ∈ vertical t n := by
  by_cases h : n = N
  · subst n
    simp only [final_column]
    exact existsUnique_eq
  simp only [other_column t n h]
  exact existsUnique_eq

theorem vertical_residues {t : Bool} {n : ℕ} (hn : n ∈ indices t) {y : ℝ} {q : ℤ}
    (hy : y-(q:ℝ)/D ∈ vertical t n) :
    q ≡ phase y (baseIndex n) - parity n [ZMOD 2] ∧
    q ≡ phase y (shearBase n) - tag t n [ZMOD (k:ℤ)] := by
  by_cases h : n = N
  · subst n
    rw [(final_column t y q).mp hy, shear_final]
    have he : phase y (baseIndex N) = ⌊(D:ℝ)*y⌋ := by simp [phase,baseIndex]
    rw [he,show parity N = 0 by decide,sub_zero]
    have hs := special_residues ((D:ℝ)*y)
    refine ⟨hs.1,hs.2.trans ?_⟩
    have h₀ : (0:ℤ) ≡ tag t N [ZMOD (k:ℤ)] := by cases t <;> decide
    simpa only [sub_zero] using h₀.sub_left ⌊(D:ℝ)*y-alpha⌋
  rw [(other_column t n h y q).mp hy, shear_ordinary hn h]
  have hs := cell_mod t n
  exact ⟨hs.1.sub_left _,hs.2.sub_left _⟩

end PlanarTiling.LiftTable
