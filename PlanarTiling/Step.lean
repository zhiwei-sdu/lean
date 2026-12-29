import PlanarTiling.CountCols
import PlanarTiling.Edges

/-! A second use of the interval identity gives the rational horizontal
step. Together with the exact vertical count this yields both labels. -/
noncomputable section
namespace PlanarTiling.Cycle.Cell
open Set Masks Mixed Intervals Corner
variable {Λ : Region} (B : Cell Λ)

theorem lane_lengths :
    ∑ i : Lane, (east i - west i) = 22050 := by
  rw [sum_lanes]
  simp only [west,east,leftX,rightX,if_true,Bool.false_eq_true,if_false,
    add_sub_add_left_eq_sub,Finset.sum_const,Finset.card_univ,cardCol,nsmul_eq_mul]
  norm_num
  ring

theorem area_identity (hc : Covers starTile Λ) :
    (B.level:ℝ)*B.d = (Fintype.card B.Idx:ℝ) * 22050 := by
  have e := folded_length B.dpos B.strip_bounds (B.constant_count hc)
  rw [← e,Fintype.sum_prod_type]
  simp only [left,right,Int.cast_one,one_mul,add_sub_add_left_eq_sub,
    lane_lengths,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem horizontal_rat (hc : Covers starTile Λ) : ∃ q : ℚ, B.d = (q:ℝ) := by
  have hn : (B.level:ℝ) ≠ 0 := by rw [B.level_eq hc]; exact (mul_pos D_pos B.hpos).ne'
  refine ⟨(Fintype.card B.Idx:ℚ)*22050/B.level,?_⟩
  push_cast
  rw [eq_div_iff hn,mul_comm,B.area_identity hc]

theorem exists_label (hc : Covers starTile Λ) :
    ∃ ρ : ℝ →ₗ[ℚ] ℝ, ρ B.d = 0 ∧ ρ 1 = 0 ∧ ρ alpha = 1 := by
  obtain ⟨ρ,h₁,hα⟩ := cut_function
  obtain ⟨q,hq⟩ := B.horizontal_rat hc
  exact ⟨ρ,by rw [hq,kill_rat h₁],h₁,hα⟩

include B in
theorem edge_data (hc : Covers starTile Λ) : EdgeData Λ := by
  obtain ⟨ρ,hd,h₁,hα⟩ := B.exists_label hc
  exact edge_of_labels hc B.dpos.ne' B.hpos B.hor B.ver hd h₁
    (by rw [hα]; norm_num) (B.level_eq hc)

end PlanarTiling.Cycle.Cell
