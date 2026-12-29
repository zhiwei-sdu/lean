import PlanarTiling.Copies
import PlanarTiling.Fold

/-! Exact counting in a large sheared period cell. Vertical integration
is a finite identity of weighted half-open intervals. -/
noncomputable section
namespace PlanarTiling.Cycle.Cell
open Set Masks Mixed Intervals
variable {Λ : Region} (B : Cell Λ)

abbrev Segment := (B.Idx × Bool) × RectIndex
abbrev Place := B.Segment × Bool

def src (q : B.Place) := B.copy q.1.1.1 q.1.1.2 q.2

def hits (z : Plane) (q : B.Place) := z - B.src q ∈ rect q.1.2

theorem exactly_one (hc : Covers starTile Λ) (z : Plane)
    (hx : z.1 ∈ Ico 0 B.d) (hy : z.2 ∈ Ico 0 B.h) : ∃! q, B.hits z q := by
  obtain ⟨p,⟨hp,h⟩,hu⟩ := at_every_point star_admissible star_rectangles hc z
  obtain ⟨a,b,j,rfl⟩ := B.covering_copy hx hy hp h
  obtain ⟨i,hi⟩ := (rect_exists _).mp h
  refine ⟨(((a,b),i),j),hi,?_⟩
  rintro ⟨⟨⟨a',b'⟩,i'⟩,j'⟩ hi'
  change z - B.copy a' b' j' ∈ rect i' at hi'
  have he := hu _ ⟨B.copy_mem a' b' j',(rect_exists _).mpr ⟨i',hi'⟩⟩
  obtain ⟨rfl,rfl,rfl⟩ := B.copy_unique he
  rw [rect_unique hi' hi]

theorem sum_hits (hc : Covers starTile Λ) (z : Plane)
    (hx : z.1 ∈ Ico 0 B.d) (hy : z.2 ∈ Ico 0 B.h) :
    ∑ q : B.Place, bit (B.hits z q) = 1 := by
  classical
  obtain ⟨q,hq,hu⟩ := B.exactly_one hc z hx hy
  rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ _),bit_yes hq]
  exact fun i _ hne => bit_no (fun hi => hne (hu i hi))

def low (i : B.Segment) : ℝ := B.Y i.1.1 i.1.2 + yl i.2
def high (i : B.Segment) : ℝ := B.Y i.1.1 i.1.2 + yr i.2
def weight (x : ℝ) (i : B.Segment) : ℤ :=
  bit (x ∈ Ico (B.X i.1.1 i.1.2 + xl i.2) (B.X i.1.1 i.1.2 + xr i.2))

theorem v_bounds (i : B.Segment) :
    0 ≤ B.low i ∧ B.low i ≤ B.high i ∧ B.high i ≤ 2*B.h := by
  obtain ⟨⟨a,b⟩,⟨⟨t,n⟩,j⟩⟩ := i
  have h := column_heights t n (Col.le n) j
  have hy := B.Y_in a b
  have hv := B.tall
  change 0 ≤ _ ∧ B.Y a b < B.h at hy
  simp only [low,high,yl,yr]
  cases t <;> simp only [height,Bool.false_eq_true,if_true,if_false] at h <;>
    exact ⟨by linarith,by linarith,by linarith⟩

theorem v_two (x y : ℝ) (i : B.Segment) :
    B.weight x i * folded B.h (B.low i) (B.high i) y =
      ∑ j : Bool, bit (B.hits (x,y) (i,j)) := by
  rw [Fintype.sum_bool,add_comm,folded,mul_add]
  simp only [weight,low,high,hits,src,copy,rect,box,mem_prod,mem_Ico,Prod.fst_sub,
    Prod.snd_sub,off,Bool.false_eq_true,if_true,if_false,sub_zero,bit_and]
  have ep (a b c : ℝ) : a - b < c ↔ a < b+c := by constructor <;> intro <;> linarith
  have eq (a b c : ℝ) : c ≤ a-b ↔ b+c ≤ a := by constructor <;> intro <;> linarith
  rw [show y - (B.Y i.1.1 i.1.2 - B.h) = y+B.h-B.Y i.1.1 i.1.2 by ring]
  simp only [ep,eq]

theorem vertical_count (hc : Covers starTile Λ) {x : ℝ} (hx : x ∈ Ico 0 B.d) :
    Constant B.h B.low B.high (B.weight x) 1 := by
  intro y hy
  have hs := B.sum_hits hc (x,y) hx hy
  rw [Fintype.sum_prod_type] at hs
  exact (Finset.sum_congr rfl (fun i _ => B.v_two x y i)).trans hs

theorem vertical_total (hc : Covers starTile Λ) {x : ℝ} (hx : x ∈ Ico 0 B.d) :
    ∑ i : B.Segment, (B.weight x i : ℝ) * (yr i.2 - yl i.2) = B.h := by
  have e := folded_length B.hpos B.v_bounds (B.vertical_count hc hx)
  simpa only [low,high,add_sub_add_left_eq_sub,Int.cast_one,one_mul] using e

end PlanarTiling.Cycle.Cell
