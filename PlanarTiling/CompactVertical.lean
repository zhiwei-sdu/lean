import PlanarTiling.CompactMoment

/-! # Vertical return from one test at the bottom face -/
noncomputable section
namespace PlanarTiling.CompactMasks
open Set
open Corner (graph nat_zero vertical_lattice_of_labels)

private def probe (a x : ℝ) : ℝ :=
  if x = min 0 a then (if 0 < a then 1 else -1) else 0

private theorem probe_sub {a y : ℝ} (ha : a ≠ 0) (hy : 0 ≤ y) :
    probe a y - probe a (a+y) = if y = 0 then 1 else 0 := by
  unfold probe
  rcases ha.lt_or_gt with h|h
  · rw [min_eq_right h.le,if_neg (not_lt.mpr h.le)]
    simp only [add_eq_left]
    split_ifs <;> linarith
  rw [min_eq_left h.le,if_pos h]
  split_ifs <;> linarith

private theorem one_face {ρ : ℝ →ₗ[ℚ] ℝ} (h : ρ 1 = 0) (ha : ρ alpha ≠ 0)
    (t : Bool) (n : Col t) (j : Bool) :
    onCol ρ (probe (ρ alpha)) t n j =
      (if t then (-1:ℝ) else 1) * ((if bottom t n j = 0 then 1 else 0) -
        (if topY t n j = 0 then 1 else 0)) := by
  obtain ⟨h₁,h₂,_⟩ := column_heights t n j
  have hb := probe_sub ha h₁
  have ht := probe_sub ha (h₁.trans h₂)
  rw [onCol_def,nat_zero h]
  cases t <;> simp only [xl0,xr0,if_true,Bool.false_eq_true,if_false,map_zero,h,zero_add] <;>
    linarith

private theorem two_faces {ρ : ℝ →ₗ[ℚ] ℝ} (h : ρ 1 = 0) (ha : ρ alpha ≠ 0)
    (t : Bool) (n : Col t) :
    onCol ρ (probe (ρ alpha)) t n false + onCol ρ (probe (ρ alpha)) t n true =
      if lo t n = 0 then 1 else 0 := by
  have lo_nonneg : 0 ≤ lo t n := (column_heights t n false).1
  have htop : hi t n ≠ 0 := (lt_of_le_of_lt lo_nonneg (ordinary t n).valid.2.1).ne'
  have hcut : cutLo ≠ 0 := (div_pos (by positivity) positive_D).ne'
  have hcut' : cutHi ≠ 0 := (lt_trans (lt_of_le_of_ne
    (show 0 ≤ cutLo by unfold cutLo; positivity) hcut.symm) displaced.valid.2.1).ne'
  rw [one_face h ha,one_face h ha]
  simp only [bottom,topY,if_true,Bool.false_eq_true,if_false,if_neg htop]
  cases t
  · by_cases he : n.val = N <;> simp [he,hcut,hcut']
  simp only [if_neg (above_zero n).ne']
  by_cases he : n.val = N <;> simp [he,hcut,hcut']

theorem cut_moment {ρ : ℝ →ₗ[ℚ] ℝ} (h : TestZero ρ) : ρ alpha = 0 := by
  by_contra ha
  have h₁ := square_moment h
  let P := probe (ρ alpha)
  let b (t : Bool) (n : Col t) := onCol ρ P t n false + onCol ρ P t n true
  have hn (t : Bool) (n : Col t) : 0 ≤ b t n := by
    unfold b P
    rw [two_faces h₁ ha]
    split <;> norm_num
  let i : Col false := ⟨k,List.mem_toFinset.mpr zero_faces.2⟩
  have hp : 0 < b false i := by
    unfold b P
    rw [two_faces h₁ ha,if_pos (show lo false i = 0 from zero_faces.1)]
    exact zero_lt_one
  have hh := h P
  rw [byColumn] at hh
  change (∑ n : Col false, b false n) + (∑ n : Col true, b true n) = 0 at hh
  exact (add_pos_of_pos_of_nonneg
    (Finset.sum_pos' (fun n _ => hn false n) ⟨i,Finset.mem_univ i,hp⟩)
    (Finset.sum_nonneg (fun n _ => hn true n))).ne' hh

theorem vertical_return {Λ : Region} (hc : Covers paperTile Λ) (hf : Full Λ) :
    ∃ t : ℝ, 0 < t ∧ Period Λ (0,t) := by
  obtain ⟨u,v,hd,hu,hv⟩ := hf
  have hl (ρ : ℝ →ₗ[ℚ] ℝ) (hu' : ρ u.1 + u.2 = 0) (hv' : ρ v.1 + v.2 = 0) :
      ρ 1 = 0 ∧ ρ alpha = 0 := by
    have h : TestZero ρ := test_corners hc hd hu hv (graph ρ) hu' hv'
    exact ⟨square_moment h,cut_moment h⟩
  obtain ⟨t,ht,m,n,e⟩ := vertical_lattice_of_labels hd hl
  exact ⟨t,ht,e.symm ▸ (hu.int_mul m).add (hv.int_mul n)⟩

end PlanarTiling.CompactMasks
