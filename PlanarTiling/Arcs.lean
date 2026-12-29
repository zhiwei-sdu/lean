import PlanarTiling.Circle

/-! Periodic integer counts for half-open arcs. The pair of floors gives
the correct count even at an endpoint and at negative arguments. -/
noncomputable section
namespace PlanarTiling.Cycle
open Set Masks Intervals Corner Mixed

def visit (d a b y : ℝ) : ℤ := ⌊(y-a)/d⌋ - ⌊(y-b)/d⌋

theorem visit_period {d : ℝ} (hd : 0 < d) (a b : ℝ) :
    Function.Periodic (visit d a b) d := by
  intro y
  have e (x : ℝ) : (y+d-x)/d = (y-x)/d + 1 := by field_simp; ring
  simp only [visit,e,Int.floor_add_one,add_sub_add_right_eq_sub]

theorem visit_base {d : ℝ} (hd : 0 < d) (a b y : ℝ) :
    Function.Periodic (fun x => visit d (x+a) (x+b) y) d := by
  intro x
  have e (c : ℝ) : (y-(x+d+c))/d = (y-(x+c))/d - 1 := by field_simp; ring
  simp only [visit,e,Int.floor_sub_one,sub_sub_sub_cancel_right]

theorem visit_split (d a b c y : ℝ) : visit d a b y + visit d b c y = visit d a c y := by
  unfold visit
  omega

theorem step_formula {d a y : ℝ} (hd : 0 < d) (hy : y ∈ Ico 0 d)
    (ha : 0 ≤ a) (ha' : a ≤ 2*d) :
    ⌊(y-a)/d⌋ = bit (a ≤ y) + bit (a ≤ y+d) - 2 := by
  apply Int.floor_eq_iff.mpr
  rw [le_div_iff₀ hd,div_lt_iff₀ hd]
  unfold bit
  split_ifs <;> norm_num <;> constructor <;> linarith [hy.1,hy.2]

theorem visit_eq {d a b y : ℝ} (hd : 0 < d) (hy : y ∈ Ico 0 d)
    (hab : 0 ≤ a ∧ a ≤ b ∧ b ≤ 2*d) :
    visit d a b y = folded d a b y := by
  obtain ⟨ha,he,hb⟩ := hab
  rw [visit,folded,step_formula hd hy ha (he.trans hb),step_formula hd hy (ha.trans he) hb,
    split_interval he,split_interval he]
  ring

def applyZ {G : Type} [AddCommGroup G] (φ : G → ℤ) : GR G →+ ℤ :=
  AddMonoidAlgebra.liftNC (AddMonoidHom.id ℤ)
    (fun g : Multiplicative G => φ g.toAdd)

theorem read_pt {d : ℝ} {F : ℝ → ℤ} (h : Function.Periodic F d) (x : ℝ) :
    applyZ (fun z : Circle d => h.lift (z - qx d alpha)) (pt d (x+alpha)) = F x := by
  rw [applyZ,pt,AddMonoidAlgebra.liftNC_single]
  change (1:ℤ) * h.lift (qx d (x+alpha) - qx d alpha) = F x
  rw [one_mul,map_add,add_sub_cancel_right]
  rfl

namespace Cell
variable {Λ : Region} (B : Cell Λ)

def sample (t : Bool) (F : ℝ → ℤ) : ℤ :=
  ∑ a : B.Idx, ∑ n : Col t, F (a.val.1 + n.val)

theorem read_mask {F : ℝ → ℤ} (h : Function.Periodic F B.d) (t : Bool) :
    applyZ (fun z : Circle B.d => h.lift (z - qx B.d alpha))
      (B.horizontal * cutMask B.d t) = B.sample t F := by
  rw [horizontal,Finset.sum_mul,map_sum,sample]
  apply Finset.sum_congr rfl
  intro a _
  rw [cutMask,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [← pt_add,← add_assoc,read_pt h]

theorem sample_eq (hc : Covers starTile Λ) {F : ℝ → ℤ} (h : Function.Periodic F B.d) :
    B.sample false F = B.sample true F := by
  rw [← B.read_mask h false,← B.read_mask h true,B.same_cut hc]

end Cell
end PlanarTiling.Cycle
