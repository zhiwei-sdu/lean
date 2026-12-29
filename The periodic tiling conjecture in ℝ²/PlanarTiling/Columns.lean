import PlanarTiling.StarCorners

/-! Regrouping the corner and interval sums into columns. -/
noncomputable section
namespace PlanarTiling
open Set Masks

abbrev Col (t : Bool) := ↥(cols t).toFinset

theorem cardCol (t : Bool) : Fintype.card (Col t) = 22050 := by
  rw [Fintype.card_coe]
  cases t
  · exact (List.toFinset_card_of_nodup both_nodup.1).trans counts.1
  · exact (List.toFinset_card_of_nodup both_nodup.2).trans counts.2

theorem Col.mem {t : Bool} (n : Col t) : n.val ∈ cols t :=
  List.mem_toFinset.mp n.property

theorem Col.le {t : Bool} (n : Col t) : n.val ≤ N := col_le (Col.mem n)

/-- The four indices are kept symbolic to avoid evaluating the large masks. -/
private theorem sum_fourways (I : Bool → Type) [∀ b, Fintype (I b)]
    {A : Type*} [AddCommMonoid A] (f : ((Σ t, I t) × Bool) → A) :
    ∑ i, f i =
    (∑ j : I false, (f (⟨false,j⟩,false) + f (⟨false,j⟩,true))) +
    (∑ j : I true, (f (⟨true,j⟩,false) + f (⟨true,j⟩,true))) := by
  rw [Fintype.sum_prod_type,Fintype.sum_sigma,Fintype.sum_bool,add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> rw [Fintype.sum_bool,add_comm]

theorem byColumn {A : Type*} [AddCommMonoid A] (f : RectIndex → A) :
    ∑ i, f i =
    (∑ j : Col false, (f (⟨false,j⟩,false) + f (⟨false,j⟩,true))) +
    (∑ j : Col true, (f (⟨true,j⟩,false) + f (⟨true,j⟩,true))) :=
  sum_fourways Col f

def xl0 (t : Bool) : ℝ := if t then alpha else 0
def xr0 (t : Bool) : ℝ := if t then 1 else alpha

theorem heightSum (t : Bool) (n : ℕ) :
    (topY t n false - bottom t n false) + (topY t n true - bottom t n true) = 1/(D:ℝ) := by
  simp only [topY,bottom,Bool.false_eq_true,if_false,if_true]
  ring

theorem column_heights (t : Bool) (n : ℕ) (hn : n ≤ N) (j : Bool) :
    height t ≤ bottom t n j ∧ bottom t n j ≤ topY t n j ∧
    topY t n j ≤ height t + 1 := by
  have hβ := offset_range n hn
  have hD := D_pos
  have hb (c : ℕ) (h : c < D) : (c:ℝ)/D + 1/D ≤ 1 := by
    rw [← add_div,div_le_iff₀ hD,one_mul]
    exact_mod_cast h
  have pa : 0 ≤ (cell t n : ℝ)/D := div_nonneg (Nat.cast_nonneg _) hD.le
  have pb : 0 ≤ (cell' t n : ℝ)/D := div_nonneg (Nat.cast_nonneg _) hD.le
  have a := hb _ (cell_crt t n).1
  have b := hb _ (cell_prime_crt t n).1
  cases j <;> simp only [bottom,topY,Bool.false_eq_true,if_false,if_true,add_div] <;>
    refine ⟨?_,?_,?_⟩ <;> linarith

theorem first_strict (t : Bool) (n : ℕ) (hn : n ≤ N) :
    bottom t n false < topY t n false := by
  simp only [bottom,topY,Bool.false_eq_true,if_false,add_div]
  linarith [(offset_range n hn).2]

theorem sum_len (t : Bool) (f : ℕ → ℝ) :
    (∑ n : Col t, f n.val) = ∑ n ∈ (cols t).toFinset, f n :=
  Finset.sum_finset_coe _ _

end PlanarTiling
