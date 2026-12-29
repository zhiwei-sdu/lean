import PlanarTiling.TableColumns

/-!
# The finite form of Lemma 2.1

Both coordinates are represented by their least nonnegative residues.
For a fixed row r and shift (ξ,y), solving w₀−w₁ = y modulo k determines
the two row coordinates of the triple. This avoids any ordering of a row.
-/
noncomputable section
namespace PlanarTiling.Table.FiniteModel
open CompactMasks
open scoped Classical

abbrev J := Fin 11025
abbrev Point := Fin 4 × J
abbrev Triple := Fin 4 × J × J

def digit (a : ℤ) : Fin 4 := ⟨(a%4).toNat,by omega⟩
def residue (a : ℤ) : J := ⟨(a%11025).toNat,by omega⟩

theorem digit_val (a : ℤ) : ((digit a).val:ℤ) = a%4 := by unfold digit; simp; omega
theorem residue_val (a : ℤ) : ((residue a).val:ℤ) = a%11025 := by unfold residue; simp; omega

def point (a : ℤ) : Point := (digit a,residue a)

theorem point_surj (z : Point) : ∃ m : ℤ, point m = z := by
  obtain ⟨i,j⟩ := z
  let m : ℤ := i.val * 11025 + j.val * 33076
  refine ⟨m,Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
  · have h : m%4 = i.val := by
      unfold m
      rw [Int.add_emod,Int.mul_emod,Int.mul_emod (j.val:ℤ)]
      norm_num
      omega
    exact_mod_cast ((digit_val m).trans h)
  have h : m%11025 = j.val := by
    unfold m
    rw [Int.add_emod,Int.mul_emod,Int.mul_emod (j.val:ℤ)]
    norm_num
    omega
  exact_mod_cast ((residue_val m).trans h)

def mask (t : Bool) (u : Point) : Prop :=
  Allowed t u.2.val ∧ (if t then u.1.val % 2 = 0 else u.1.val < 2)

theorem project_allowed (t : Bool) (a : ℤ) :
    Allowed t (point a).2.val ↔ Allowed t a := by
  change Allowed t (residue a).val ↔ _
  rw [residue_val]
  unfold Allowed
  have h (r : ℤ) (hr : r ∣ 11025) : a%11025%r = a%r :=
    (Int.mod_modEq a 11025).of_dvd hr
  rw [h 9 (by decide),h 25 (by decide),h 7 (by decide),h 3 (by decide),
    h 5 (by decide),h 49 (by decide)]

private theorem project_mask (t : Bool) (a : ℤ) :
    mask t (point a) ↔ InMask t a := by
  rw [mask,InMask,project_allowed]
  apply and_congr_right
  intro _
  have h : ((point a).1.val:ℤ) = a%4 := digit_val a
  cases t <;> simp only [if_true,Bool.false_eq_true,if_false] <;> omega

theorem mask_point {t : Bool} {u : Point} :
    mask t u ↔ ∃ n ∈ indices t, point n = u := by
  obtain ⟨a,rfl⟩ := point_surj u
  rw [project_mask]
  constructor
  · intro h
    obtain ⟨n,⟨hn,he⟩,_⟩ := mask_lift h
    have eq : (n:ℤ) ≡ a [ZMOD 44100] := he
    have h₁ : (n:ℤ)%4 = a%4 := eq.of_dvd (by decide)
    have h₂ : (n:ℤ)%11025 = a%11025 := eq.of_dvd (by decide)
    exact ⟨n,hn,by simp only [point,digit,residue,h₁,h₂]⟩
  rintro ⟨n,hn,e⟩
  rw [← project_mask,← e,project_mask]
  exact mask_mem hn

end PlanarTiling.Table.FiniteModel
