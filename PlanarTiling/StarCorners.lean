import PlanarTiling.Balance
import PlanarTiling.Area
import PlanarTiling.Rectangles

/-! The mixed corner equation for every complement of the actual tile.
The empty piece at n = 0 contributes zero. -/

noncomputable section
namespace PlanarTiling
open Set Mixed Masks

def xl (i : RectIndex) := leftX i.1.1 i.1.2
def xr (i : RectIndex) := rightX i.1.1 i.1.2
def yl (i : RectIndex) := bottom i.1.1 i.1.2 i.2
def yr (i : RectIndex) := topY i.1.1 i.1.2 i.2
def rect (i : RectIndex) := box (xl i) (xr i) (yl i) (yr i)

theorem rect_sizes (i : RectIndex) : xl i ≤ xr i ∧ yl i ≤ yr i := by
  obtain ⟨⟨t,n⟩,b⟩ := i
  constructor
  · have := alpha_range
    cases t <;> simp [xl,xr,leftX,rightX] <;> linarith
  · have h := offset_range n (col_le (List.mem_toFinset.mp n.property))
    cases b
    · simp only [yl,yr,topY,bottom,Bool.false_eq_true,if_false,add_div]
      linarith
    · simp only [yl,yr,topY,bottom,if_true]
      linarith

theorem rect_slab {x : Plane} {t : Bool} {n : ↥(cols t).toFinset} {j : Bool}
    (h : x ∈ rect (⟨t,n⟩,j)) : x ∈ slab t n := by
  refine ⟨h.1,?_⟩
  cases j
  · exact Or.inl h.2
  · exact Or.inr h.2

theorem rect_unique {x : Plane} {i j : RectIndex}
    (h : x ∈ rect i) (k : x ∈ rect j) : i = j := by
  obtain ⟨⟨t,n⟩,b⟩ := i
  obtain ⟨⟨s,m⟩,c⟩ := j
  obtain ⟨hn,rfl⟩ := slab_unique (rect_slab h) (rect_slab k)
  have hm : n = m := Subtype.ext hn
  subst m
  have hd := Set.disjoint_left.mp (piece_disj t n (col_le (List.mem_toFinset.mp n.property)))
  cases b <;> cases c
  · rfl
  · exact (hd h.2 k.2).elim
  · exact (hd k.2 h.2).elim
  · rfl

theorem rect_exists (x : Plane) : x ∈ starTile ↔ ∃ i, x ∈ rect i := by
  constructor
  · rintro ⟨t,n,hn,hx,hy⟩
    have h := (slab_mem x t n).mpr ⟨hx,hy⟩
    let i : ↥(cols t).toFinset := ⟨n,List.mem_toFinset.mpr hn⟩
    rcases h.2 with h'|h'
    · exact ⟨(⟨t,i⟩,false),h.1,h'⟩
    · exact ⟨(⟨t,i⟩,true),h.1,h'⟩
  · rintro ⟨⟨⟨t,n⟩,j⟩,h⟩
    exact ⟨t,n,List.mem_toFinset.mp n.property,(slab_mem x t n).mp (rect_slab h)⟩

theorem rect_partition (x : Plane) :
    (∑ i : RectIndex, bit (x ∈ rect i)) = bit (x ∈ starTile) := by
  classical
  by_cases h : x ∈ starTile
  · obtain ⟨i,hi⟩ := (rect_exists x).mp h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),bit_yes hi,bit_yes h]
    exact fun j _ hne => bit_no (fun hj => hne (rect_unique hj hi))
  · rw [bit_no h]
    exact Finset.sum_eq_zero fun i _ => bit_no (fun hi => h ((rect_exists x).mpr ⟨i,hi⟩))

theorem star_corners {Λ : Region} (hc : Covers starTile Λ) (x : Plane) :
    (∑ i : RectIndex, corners (fun v => bit (v ∈ Λ)) x (xl i) (xr i) (yl i) (yr i)) = 0 :=
  balance star_admissible star_rectangles hc xl xr yl yr
    (fun i => (rect_sizes i).1) (fun i => (rect_sizes i).2) rect_partition x

end PlanarTiling
