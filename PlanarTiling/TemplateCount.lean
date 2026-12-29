import PlanarTiling.Arcs

/-! From the equality at the irrational cut to two identical constant
levels on a single integer orbit. -/
noncomputable section
namespace PlanarTiling.Cycle
open Set Masks Intervals IntegerLevel

theorem mask_sum (s : List ℕ) (x : SeqZ) (n : ℕ) :
    maskAt s x n = (s.map fun a => x (n+a)).sum := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [maskAt,List.map_cons,List.sum_cons,ih]

theorem mask_columns (t : Bool) (x : SeqZ) (n : ℕ) :
    maskAt (cols t) x n = ∑ a : Col t, x (n+a.val) := by
  have h : (cols t).Nodup := by cases t; exact both_nodup.1; exact both_nodup.2
  rw [mask_sum,← List.sum_toFinset _ h]
  exact (Finset.sum_finset_coe (fun a => x (n+a)) _).symm

namespace Cell
variable {Λ : Region} (B : Cell Λ)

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

theorem spliced (hc : Covers starTile Λ) {x : ℝ} (hx : x ∈ Ico 0 B.d) :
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

theorem portion_swap (hc : Covers starTile Λ) (t u : Bool) (x : ℝ) :
    B.sample t (B.portion u x) = B.sample u (B.portion u x) := by
  have h := B.sample_eq hc (visit_base B.dpos (xl0 u) (xr0 u) x)
  cases t <;> cases u
  · rfl
  · exact h
  · exact h.symm
  · rfl

def fullWindow (x y : ℝ) := visit B.d y (y+1) x

theorem full_inside (hc : Covers starTile Λ) (t : Bool) {x : ℝ} (hx : x ∈ Ico 0 B.d) :
    B.sample t (B.fullWindow x) = B.level := by
  have e := B.spliced hc hx
  rw [← B.portion_swap hc t false x,← B.portion_swap hc t true x] at e
  simp only [sample,← Finset.sum_add_distrib] at e
  simp only [portions] at e
  exact e

theorem full_count (hc : Covers starTile Λ) (t : Bool) (x : ℝ) :
    B.sample t (B.fullWindow x) = B.level := by
  have h (y : ℝ) : B.fullWindow (wrap B.d x) y = B.fullWindow x y := by
    have e := (visit_period B.dpos y (y+1)).zsmul ⌊x/B.d⌋ (wrap B.d x)
    rw [zsmul_eq_mul,wrap,sub_add_cancel] at e
    exact e.symm
  rw [← (show B.fullWindow (wrap B.d x) = B.fullWindow x from funext h)]
  exact B.full_inside hc t (wrap_in B.dpos _)

def seq (n : ℕ) : ℤ := ∑ a : B.Idx, B.fullWindow (-(n:ℝ)) a.val.1

theorem on_orbit (hc : Covers starTile Λ) (t : Bool) (n : ℕ) :
    maskAt (cols t) B.seq n = B.level := by
  rw [mask_columns,← B.full_count hc t (-(n:ℝ)),sample,Finset.sum_comm]
  unfold seq
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  simp only [fullWindow,visit,Nat.cast_add]
  rw [show -((n:ℝ) + ↑i.val) - a.val.1 = -↑n - (a.val.1+i.val) by ring,
    show -((n:ℝ) + ↑i.val) - (a.val.1+1) = -↑n - (a.val.1+i.val+1) by ring]

end Cell
end PlanarTiling.Cycle
