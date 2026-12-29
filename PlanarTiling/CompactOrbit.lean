import PlanarTiling.CompactCounts

/-!
# Separating the two horizontal masks

Use the irrational cut to isolate equal measures on the horizontal
circle. Joining both portions produces a unit interval. Sampling it
along one integer orbit gives two equal constant mask sums.
-/
noncomputable section
namespace PlanarTiling.CompactMasks
open Set Corner Intervals IntegerLevel
open Cycle (Circle qx pt pt_period pt_add circle_label visit visit_base visit_split
  visit_eq visit_period applyZ read_pt wrap wrap_in mask_sum)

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

theorem mask_columns (t : Bool) (x : SeqZ) (n : ℕ) :
    maskAt (indices t) x n = ∑ a : Col t, x (n+a.val) := by
  have h : (indices t).Nodup := by cases t; exact both_nodup.1; exact both_nodup.2
  rw [mask_sum,← List.sum_toFinset _ h]
  exact (Finset.sum_finset_coe (fun a => x (n+a)) _).symm

namespace Window
variable {Λ : Region} (B : Window Λ)

def horizontal : GR (Circle B.d) := ∑ a : B.Idx, pt B.d a.val.1

theorem arc_balance (hc : Covers paperTile Λ) : B.horizontal * arcMask B.d = 0 := by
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

theorem same_cut (hc : Covers paperTile Λ) :
    B.horizontal * cutMask B.d false = B.horizontal * cutMask B.d true := by
  obtain ⟨ρ,hd,h₁,hα⟩ := B.exists_label hc
  obtain ⟨f,hf⟩ := circle_label hd
  have h := separate f (B.arc_balance hc) 1
  rw [arc_restrict h₁ hα hf,mul_sub,sub_eq_zero] at h
  exact h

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

theorem sample_eq (hc : Covers paperTile Λ) {F : ℝ → ℤ} (h : Function.Periodic F B.d) :
    B.sample false F = B.sample true F := by
  rw [← B.read_mask h false,← B.read_mask h true,B.same_cut hc]

def portion (t : Bool) (x y : ℝ) : ℤ :=
  visit B.d (y+xl0 t) (y+xr0 t) x

theorem portions (x y : ℝ) :
    B.portion false x y + B.portion true x y = visit B.d y (y+1) x := by
  simp only [portion,xl0,xr0,Bool.false_eq_true,if_true,if_false,add_zero,visit_split]

theorem portion_eq {x : ℝ} (hx : x ∈ Ico 0 B.d) (a : B.Idx) (t : Bool) (n : Col t) :
    B.portion t x (a.val.1+n.val) =
      folded B.d (B.left (a,⟨t,n⟩)) (B.right (a,⟨t,n⟩)) x := by
  rw [← visit_eq B.dpos hx (B.strip_bounds _)]
  simp only [left,right,west,east,leftX,rightX,portion,xl0,xr0,add_assoc]

theorem spliced (hc : Covers paperTile Λ) {x : ℝ} (hx : x ∈ Ico 0 B.d) :
    B.sample false (B.portion false x) + B.sample true (B.portion true x) = B.level := by
  have e := B.constant_count hc x hx
  simp only [one_mul] at e
  rw [Fintype.sum_prod_type] at e
  rw [sample,sample,← Finset.sum_add_distrib]
  refine Eq.trans ?_ e
  apply Finset.sum_congr rfl
  intro a _
  rw [sum_lanes]
  exact congrArg₂ (fun m n : ℤ => m+n)
    (Finset.sum_congr rfl fun i _ => B.portion_eq hx a false i)
    (Finset.sum_congr rfl fun i _ => B.portion_eq hx a true i)

theorem portion_swap (hc : Covers paperTile Λ) (t u : Bool) (x : ℝ) :
    B.sample t (B.portion u x) = B.sample u (B.portion u x) := by
  have h := B.sample_eq hc (visit_base B.dpos (xl0 u) (xr0 u) x)
  cases t <;> cases u
  · rfl
  · exact h
  · exact h.symm
  · rfl

def fullWindow (x y : ℝ) := visit B.d y (y+1) x

theorem full_inside (hc : Covers paperTile Λ) (t : Bool) {x : ℝ} (hx : x ∈ Ico 0 B.d) :
    B.sample t (B.fullWindow x) = B.level := by
  have e := B.spliced hc hx
  rw [← B.portion_swap hc t false x,← B.portion_swap hc t true x] at e
  simp only [sample,← Finset.sum_add_distrib] at e
  simp only [portions] at e
  exact e

theorem full_count (hc : Covers paperTile Λ) (t : Bool) (x : ℝ) :
    B.sample t (B.fullWindow x) = B.level := by
  have h (y : ℝ) : B.fullWindow (wrap B.d x) y = B.fullWindow x y := by
    have e := (visit_period B.dpos y (y+1)).zsmul ⌊x/B.d⌋ (wrap B.d x)
    rw [zsmul_eq_mul,wrap,sub_add_cancel] at e
    exact e.symm
  rw [← (show B.fullWindow (wrap B.d x) = B.fullWindow x from funext h)]
  exact B.full_inside hc t (wrap_in B.dpos _)

def seq (n : ℕ) : ℤ := ∑ a : B.Idx, B.fullWindow (-(n:ℝ)) a.val.1

theorem on_orbit (hc : Covers paperTile Λ) (t : Bool) (n : ℕ) :
    maskAt (indices t) B.seq n = B.level := by
  rw [mask_columns,← B.full_count hc t (-(n:ℝ)),sample,Finset.sum_comm]
  unfold seq
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  simp only [fullWindow,visit,Nat.cast_add]
  rw [show -((n:ℝ) + ↑i.val) - a.val.1 = -↑n - (a.val.1+i.val) by ring,
    show -((n:ℝ) + ↑i.val) - (a.val.1+1) = -↑n - (a.val.1+i.val+1) by ring]

end Window
end PlanarTiling.CompactMasks
