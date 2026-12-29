import PlanarTiling.CompactWindow

/-! # The two constant counts for the new tile

Integrate the vertical sections in one sheared cell. A second
interval count in the horizontal direction forces a rational step.
-/
noncomputable section
namespace PlanarTiling.CompactMasks
open Set Mixed Intervals Corner

abbrev Lane := Σ t : Bool, Col t
def west (l : Lane) : ℝ := leftX l.1 l.2
def east (l : Lane) : ℝ := rightX l.1 l.2

private theorem sum_lr {A : Type*} [AddCommMonoid A] (I : Bool → Type)
    [∀ t, Fintype (I t)] (f : (Σ t, I t) → A) :
    ∑ i, f i = (∑ i : I false, f ⟨false,i⟩) + ∑ i : I true, f ⟨true,i⟩ := by
  rw [Fintype.sum_sigma,Fintype.sum_bool,add_comm]

theorem sum_lanes {A : Type*} [AddCommMonoid A] (f : Lane → A) :
    ∑ l, f l = (∑ n : Col false, f ⟨false,n⟩) + ∑ n : Col true, f ⟨true,n⟩ :=
  sum_lr Col f

theorem lane_bounds (l : Lane) :
    0 ≤ west l ∧ west l ≤ east l ∧ east l ≤ (N:ℝ)+1 := by
  obtain ⟨t,n⟩ := l
  have h : (n.val:ℝ) ≤ N := by exact_mod_cast Col.le n
  have a := alpha_range
  have b : (0:ℝ) ≤ n.val := Nat.cast_nonneg _
  cases t <;> simp only [west,east,leftX,rightX,Bool.false_eq_true,if_false,if_true] <;>
    exact ⟨by linarith,by linarith,by linarith⟩

namespace Window
variable {Λ : Region} (B : Window Λ)

abbrev Strip := B.Idx × Lane
def left (i : B.Strip) : ℝ := i.1.val.1 + west i.2
def right (i : B.Strip) : ℝ := i.1.val.1 + east i.2
def short (x : ℝ) (p : B.Idx × Bool) (l : Lane) : ℤ :=
  bit (x ∈ Ico (B.X p.1 p.2 + west l) (B.X p.1 p.2 + east l))

theorem strip_bounds (i : B.Strip) :
    0 ≤ B.left i ∧ B.left i ≤ B.right i ∧ B.right i ≤ 2*B.d := by
  have h := lane_bounds i.2
  have r := (B.rep i.1).2.1
  have w := B.wide_enough
  simp only [mem_Ico] at r
  unfold left right
  exact ⟨by linarith,by linarith,by linarith⟩

theorem one_height (x : ℝ) (p : B.Idx × Bool) (l : Lane) :
    ∑ j : Bool, (B.weight x (p,(l,j)) : ℝ) * (yr (l,j) - yl (l,j)) =
      (B.short x p l : ℝ) * (1/D) := by
  rw [Fintype.sum_bool,add_comm]
  change (B.short x p l : ℝ) * (topY l.1 l.2 false - bottom l.1 l.2 false) +
    (B.short x p l : ℝ) * (topY l.1 l.2 true - bottom l.1 l.2 true) = _
  rw [← mul_add,heightSum]

theorem sum_height (x : ℝ) (p : B.Idx × Bool) :
    ∑ i : RectIndex, (B.weight x (p,i) : ℝ) * (yr i - yl i) =
      (↑(∑ l, B.short x p l) : ℝ) * (1/D) := by
  rw [Fintype.sum_prod_type,Int.cast_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => B.one_height x p l

theorem vertical_integer (hc : Covers paperTile Λ) {x : ℝ} (hx : x ∈ Ico 0 B.d) :
    (↑(∑ p : B.Idx × Bool, ∑ l, B.short x p l) : ℝ) = D*B.h := by
  have h := B.vertical_total hc hx
  rw [Fintype.sum_prod_type] at h
  have e : (↑(∑ p : B.Idx × Bool, ∑ l, B.short x p l) : ℝ) * (1/D) = B.h := by
    rw [Int.cast_sum,Finset.sum_mul]
    exact (Finset.sum_congr rfl fun p _ => (B.sum_height x p).symm).trans h
  rw [← e]
  have hd := positive_D.ne'
  field_simp

theorem both_short (x : ℝ) (a : B.Idx) (l : Lane) :
    (∑ b : Bool, B.short x (a,b) l) = folded B.d (B.left (a,l)) (B.right (a,l)) x := by
  rw [Fintype.sum_bool,add_comm]
  have he (p q : ℝ) :
      x ∈ Ico (a.val.1-B.d+p) (a.val.1-B.d+q) ↔
      x+B.d ∈ Ico (a.val.1+p) (a.val.1+q) := by
    simp only [mem_Ico]
    constructor <;> rintro ⟨v,w⟩ <;> constructor <;> linarith
  simp only [short,Cycle.Cell.X,Cycle.off,if_true,Bool.false_eq_true,if_false,sub_zero,folded,left,right,he]

def total (x : ℝ) : ℤ := ∑ i : B.Strip, folded B.d (B.left i) (B.right i) x
def level : ℤ := B.total 0

private theorem switch {I J : Type} [Fintype I] [Fintype J]
    (f : I × J → ℤ) (g : I × Bool → J → ℤ)
    (e : ∀ i j, ∑ b, g (i,b) j = f (i,j)) :
    ∑ p, f p = ∑ q, ∑ j, g q j := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (fun q => ∑ j, g q j)]
  apply Finset.sum_congr rfl
  intro i _
  exact (Finset.sum_congr rfl fun j _ => (e i j).symm).trans Finset.sum_comm

theorem total_eq (hc : Covers paperTile Λ) {x : ℝ} (hx : x ∈ Ico 0 B.d) :
    (B.total x : ℝ) = D*B.h := by
  have e := switch (fun i : B.Strip => folded B.d (B.left i) (B.right i) x)
    (B.short x) (B.both_short x)
  exact (congrArg (fun z : ℤ => (z:ℝ)) e).trans (B.vertical_integer hc hx)

theorem level_eq (hc : Covers paperTile Λ) : (B.level : ℝ) = D*B.h :=
  B.total_eq hc ⟨le_rfl,B.dpos⟩

theorem constant_count (hc : Covers paperTile Λ) :
    Constant B.d B.left B.right (fun _ => 1) B.level := by
  intro x hx
  simp only [one_mul]
  have e := (B.total_eq hc hx).trans (B.level_eq hc).symm
  exact_mod_cast (show (B.total x:ℝ) = (B.level:ℝ) from e)

theorem lane_lengths :
    ∑ i : Lane, (east i - west i) = 210 := by
  rw [sum_lanes]
  simp only [west,east,leftX,rightX,if_true,Bool.false_eq_true,if_false,
    add_sub_add_left_eq_sub,Finset.sum_const,Finset.card_univ,cardCol,nsmul_eq_mul]
  norm_num
  ring

theorem area_identity (hc : Covers paperTile Λ) :
    (B.level:ℝ)*B.d = (Fintype.card B.Idx:ℝ) * 210 := by
  have e := folded_length B.dpos B.strip_bounds (B.constant_count hc)
  rw [← e,Fintype.sum_prod_type]
  simp only [left,right,Int.cast_one,one_mul,add_sub_add_left_eq_sub,
    lane_lengths,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem horizontal_rat (hc : Covers paperTile Λ) : ∃ q : ℚ, B.d = (q:ℝ) := by
  have hn : (B.level:ℝ) ≠ 0 := by rw [B.level_eq hc]; exact (mul_pos positive_D B.hpos).ne'
  refine ⟨(Fintype.card B.Idx:ℚ)*210/B.level,?_⟩
  push_cast
  rw [eq_div_iff hn,mul_comm,B.area_identity hc]

theorem exists_label (hc : Covers paperTile Λ) :
    ∃ ρ : ℝ →ₗ[ℚ] ℝ, ρ B.d = 0 ∧ ρ 1 = 0 ∧ ρ alpha = 1 := by
  obtain ⟨ρ,h₁,hα⟩ := cut_function
  obtain ⟨q,hq⟩ := B.horizontal_rat hc
  exact ⟨ρ,by rw [hq,kill_rat h₁],h₁,hα⟩

end Window
end PlanarTiling.CompactMasks
