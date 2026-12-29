import PlanarTiling.OneSlice

/-! The vertical return height is rational. A single folded slice is
sufficient even when the actual complement has no periods. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Cycle Masks Mixed Intervals
namespace Slice
variable (B : Slice)

def low (i : B.Segment) : ℝ := i.1.val.2 + yl i.2
def high (i : B.Segment) : ℝ := i.1.val.2 + yr i.2
def weight (i : B.Segment) : ℤ :=
  bit (0 ∈ Ico (i.1.val.1 + xl i.2) (i.1.val.1 + xr i.2))

theorem bounds (i : B.Segment) :
    0 ≤ B.low i ∧ B.low i ≤ B.high i ∧ B.high i ≤ 2*B.h := by
  obtain ⟨a,⟨⟨t,n⟩,j⟩⟩ := i
  have h := column_heights t n (Col.le n) j
  have hy := (B.rep a).2.2
  have hv := B.tall
  change 0 ≤ a.val.2 ∧ a.val.2 < B.h at hy
  simp only [low,high,yl,yr]
  cases t <;> simp only [height,Bool.false_eq_true,if_true,if_false] at h <;>
    exact ⟨by linarith,by linarith,by linarith⟩

theorem pair_eq (y : ℝ) (i : B.Segment) :
    B.weight i * folded B.h (B.low i) (B.high i) y =
      ∑ j : Bool, bit (B.hits y (i,j)) := by
  rw [Fintype.sum_bool,add_comm,folded,mul_add]
  simp only [weight,low,high,hits,copy,rect,box,mem_prod,mem_Ico,Prod.fst_sub,
    Prod.snd_sub,off,Bool.false_eq_true,if_true,if_false,sub_zero,bit_and]
  have ep (a b c : ℝ) : a - b < c ↔ a < b+c := by constructor <;> intro <;> linarith
  have eq (a b c : ℝ) : c ≤ a-b ↔ b+c ≤ a := by constructor <;> intro <;> linarith
  rw [show y - (i.1.val.2 - B.h) = y+B.h-i.1.val.2 by ring]
  simp only [ep,eq]

theorem total :
    ∑ i : B.Segment, (B.weight i : ℝ) * (yr i.2 - yl i.2) = B.h := by
  have hc : Constant B.h B.low B.high B.weight 1 := by
    intro y hy
    have hs : ∑ q : B.Place, bit (B.hits y q) = 1 := by
      classical
      obtain ⟨q,hq,hu⟩ := B.exactly_one hy
      rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ _),bit_yes hq]
      exact fun i _ hne => bit_no (fun hi => hne (hu i hi))
    rw [Fintype.sum_prod_type] at hs
    exact (Finset.sum_congr rfl (fun i _ => B.pair_eq y i)).trans hs
  have e := folded_length (show 0 < B.h by linarith [B.tall]) B.bounds hc
  simpa only [low,high,add_sub_add_left_eq_sub,Int.cast_one,one_mul] using e

theorem integer : ∃ c : ℤ, (c:ℝ) = D*B.h := by
  let w := fun (p : B.Idx) (l : Lane) =>
    bit (0 ∈ Ico (p.val.1 + west l) (p.val.1 + east l))
  have he (p : B.Idx) (l : Lane) :
      ∑ j : Bool, (B.weight (p,(l,j)) : ℝ) * (yr (l,j) - yl (l,j)) =
        (w p l : ℝ) * (1/D) := by
    rw [Fintype.sum_bool,add_comm]
    change (w p l : ℝ) * (topY l.1 l.2 false - bottom l.1 l.2 false) +
      (w p l : ℝ) * (topY l.1 l.2 true - bottom l.1 l.2 true) = _
    rw [← mul_add,heightSum]
  refine ⟨∑ p, ∑ l, w p l,?_⟩
  have h := B.total
  rw [Fintype.sum_prod_type] at h
  have e : (↑(∑ p, ∑ l, w p l) : ℝ) * (1/D) = B.h := by
    simp only [Int.cast_sum,Finset.sum_mul]
    apply Eq.trans _ h
    apply Finset.sum_congr rfl
    intro p _
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun l _ => (he p l).symm
  rw [← e]
  have hd := D_pos.ne'
  field_simp

end Slice

theorem integer_return {Λ : Region} {u v : Plane}
    (hc : Covers starTile Λ) (hd : det u v ≠ 0) (h : CosetCover Λ u v) :
    ∃ (t : ℝ) (c : ℤ), 0 < t ∧ (0,t) ∈ lattice u v ∧ (c:ℝ) = D*t := by
  have hb : Bornology.IsBounded sliceZone := isCompact_Icc.isBounded
  obtain ⟨t,Γ,ht,hm,hg,he⟩ := vertical_return hc hd h
    (hb.prod (isCompact_Icc (a := (-2:ℝ)) (b := 0)).isBounded)
  let B : Slice := ⟨Γ,hg,t,ht,he⟩
  obtain ⟨c,hh⟩ := B.integer
  exact ⟨t,c,by linarith,hm,hh⟩

end PlanarTiling.Shift
