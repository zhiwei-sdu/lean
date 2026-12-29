import PlanarTiling.Step

/-! Separate the horizontal atoms of a constant weighted arc cover.
The cut has label one, and both outer edges have label zero. -/
noncomputable section
namespace PlanarTiling.Cycle
open Set Masks Intervals Corner

abbrev Circle (d : ℝ) := ℝ ⧸ AddSubgroup.zmultiples d
def qx (d : ℝ) : ℝ →+ Circle d := QuotientAddGroup.mk' (AddSubgroup.zmultiples d)
def pt (d x : ℝ) : GR (Circle d) := AddMonoidAlgebra.single (qx d x) 1

theorem pt_add (d x y : ℝ) : pt d (x+y) = pt d x * pt d y := by
  simp only [pt,map_add,AddMonoidAlgebra.single_mul_single,one_mul]

theorem pt_period (d x : ℝ) : pt d (x+d) = pt d x := by
  have h : qx d d = 0 := (QuotientAddGroup.eq_zero_iff d).mpr (AddSubgroup.mem_zmultiples d)
  simp only [pt,map_add,h,add_zero]

theorem circle_label {d : ℝ} {ρ : ℝ →ₗ[ℚ] ℝ} (hd : ρ d = 0) :
    ∃ f : Circle d →+ ℝ, ∀ x, f (qx d x) = ρ x := by
  have hm : AddSubgroup.zmultiples d ≤ ρ.toAddMonoidHom.ker := by
    intro x hx
    obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    change ρ (n • d) = 0
    rw [map_zsmul,hd,smul_zero]
  exact ⟨QuotientAddGroup.lift _ _ hm,fun x => rfl⟩

def arcMask (d : ℝ) : GR (Circle d) := ∑ l, (pt d (east l) - pt d (west l))
def cutMask (d : ℝ) (t : Bool) : GR (Circle d) := ∑ n : Col t, pt d (n.val+alpha)

theorem arc_restrict {d : ℝ} {ρ : ℝ →ₗ[ℚ] ℝ} (h₁ : ρ 1 = 0) (hα : ρ alpha = 1)
    {f : Circle d →+ ℝ} (hf : ∀ x, f (qx d x) = ρ x) :
    part f (arcMask d) 1 = cutMask d false - cutMask d true := by
  have step (t : Bool) (n : Col t) :
      phase f 1 (pt d (east ⟨t,n⟩) - pt d (west ⟨t,n⟩)) =
      if t then -pt d (n.val+alpha) else pt d (n.val+alpha) := by
    cases t <;> simp [pt,east,west,rightX,leftX,phase_single,hf,nat_zero h₁,h₁,hα]
  change phase f 1 (arcMask d) = _
  rw [arcMask,map_sum,sum_lanes]
  simp only [step,Bool.false_eq_true,if_false,if_true,Finset.sum_neg_distrib,cutMask]
  rw [sub_eq_add_neg]

namespace Cell
variable {Λ : Region} (B : Cell Λ)

def horizontal : GR (Circle B.d) := ∑ a : B.Idx, pt B.d a.val.1

theorem arc_balance (hc : Covers starTile Λ) : B.horizontal * arcMask B.d = 0 := by
  have e : pt B.d B.d = pt B.d 0 := by simpa only [zero_add] using pt_period B.d 0
  have ht := folded_test B.dpos B.strip_bounds (B.constant_count hc) (pt B.d)
    (fun x => by rw [pt_period,sub_self,e,sub_self])
  simp only [one_smul] at ht
  rw [e,sub_self,smul_zero] at ht
  rw [Fintype.sum_prod_type] at ht
  rw [horizontal,Finset.sum_mul]
  refine Eq.trans ?_ ht
  apply Finset.sum_congr rfl
  intro a _
  rw [arcMask,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_sub,← pt_add,← pt_add]
  rfl

theorem same_cut (hc : Covers starTile Λ) :
    B.horizontal * cutMask B.d false = B.horizontal * cutMask B.d true := by
  obtain ⟨ρ,hd,h₁,hα⟩ := B.exists_label hc
  obtain ⟨f,hf⟩ := circle_label hd
  have h := separate f (B.arc_balance hc) 1
  rw [arc_restrict h₁ hα hf,mul_sub,sub_eq_zero] at h
  exact h

end Cell
end PlanarTiling.Cycle
