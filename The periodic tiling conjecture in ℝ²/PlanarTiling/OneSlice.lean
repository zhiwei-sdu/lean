import PlanarTiling.ReturnHeight

/-! On one vertical line, matching the two boundary windows suffices
to count a complete period of the vertical sections. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Cycle Masks Mixed
open scoped Pointwise

structure Slice where
  centers : Region
  cover : Covers starTile centers
  h : ℝ
  tall : 2 < h
  matchAt : ∀ x ∈ sliceZone ×ˢ Icc (-2:ℝ) 0,
    (x ∈ centers ↔ x+((0,h) : Plane) ∈ centers)

namespace Slice
variable (B : Slice)

def pts : Finset Plane :=
  (centers_finite star_admissible B.cover
    ((show Bornology.IsBounded sliceZone from isCompact_Icc.isBounded).prod
      (isCompact_Icc.isBounded.subset (Ico_subset_Icc_self (a := 0) (b := B.h))))).toFinset

theorem mem_pts (p : Plane) : p ∈ B.pts ↔
    p ∈ B.centers ∧ p.1 ∈ sliceZone ∧ p.2 ∈ Ico 0 B.h := by
  unfold pts
  rw [Set.Finite.mem_toFinset]
  rfl

abbrev Idx := ↥B.pts

theorem rep (p : B.Idx) :
    p.val ∈ B.centers ∧ p.val.1 ∈ sliceZone ∧ p.val.2 ∈ Ico 0 B.h :=
  (B.mem_pts _).mp p.property

def copy (p : B.Idx) (b : Bool) : Plane := (p.val.1,p.val.2-off b B.h)

theorem copy_injective {a b : B.Idx} {i j : Bool} (he : B.copy a i = B.copy b j) :
    a = b ∧ i = j := by
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  obtain ⟨e1,e2⟩ := side_unique (B.rep a).2.2 (B.rep b).2.2 h2
  exact ⟨Subtype.ext (Prod.ext h1 e2),e1⟩

theorem source {y : ℝ} (hy : y ∈ Ico 0 B.h) {p : B.Idx} {i : Bool}
    (hx : ((0,y) : Plane)-B.copy p i ∈ starTile) : B.copy p i ∈ B.centers := by
  cases i with
  | false => simpa [copy,off] using (B.rep p).1
  | true =>
    obtain ⟨hx',_,h2⟩ := star_slice_bound hx
    have he : (B.copy p true).2 = p.val.2 - B.h := rfl
    have hu : (B.copy p true).2 ∈ Icc (-2:ℝ) 0 :=
      ⟨by linarith [hy.1],by linarith [(B.rep p).2.2.2]⟩
    apply (B.matchAt _ ⟨hx',hu⟩).mpr
    simpa [copy,off,Prod.mk_add_mk] using (B.rep p).1

theorem lift {x : Plane} {y : ℝ} (hy : y ∈ Ico 0 B.h) (hc : x ∈ B.centers)
    (hx : ((0,y) : Plane)-x ∈ starTile) : ∃ p : B.Idx, ∃ i, B.copy p i = x := by
  obtain ⟨hx',h1,h2⟩ := star_slice_bound hx
  by_cases h : 0 ≤ x.2
  · have hm : x ∈ B.pts := (B.mem_pts _).mpr
      ⟨hc,hx',h,by linarith [hy.2]⟩
    exact ⟨⟨x,hm⟩,false,by simp [copy,off]⟩
  · have hm : x+((0,B.h):Plane) ∈ B.centers :=
      (B.matchAt _ ⟨hx',by linarith [hy.1],by linarith⟩).mp hc
    have hm' : x+((0,B.h):Plane) ∈ B.pts := by
      refine (B.mem_pts _).mpr ⟨hm,?_,?_⟩
      · simpa using hx'
      · change 0 ≤ x.2+B.h ∧ x.2+B.h < B.h
        constructor <;> linarith [hy.1,B.tall]
    exact ⟨⟨_,hm'⟩,true,by simp [copy,off]⟩

abbrev Segment := B.Idx × RectIndex
abbrev Place := B.Segment × Bool

def hits (y : ℝ) (q : B.Place) : Prop := ((0,y) : Plane)-B.copy q.1.1 q.2 ∈ rect q.1.2

theorem exactly_one {y : ℝ} (hy : y ∈ Ico 0 B.h) : ∃! q, B.hits y q := by
  obtain ⟨x,⟨hx,h⟩,hu⟩ := at_every_point star_admissible star_rectangles B.cover (0,y)
  obtain ⟨a,i,rfl⟩ := B.lift hy hx h
  obtain ⟨j,hj⟩ := (rect_exists _).mp h
  refine ⟨((a,j),i),hj,?_⟩
  rintro ⟨⟨a',j'⟩,i'⟩ hj'
  change ((0,y):Plane)-B.copy a' i' ∈ rect j' at hj'
  have ht := (rect_exists _).mpr ⟨j',hj'⟩
  have he := hu _ ⟨B.source hy ht,ht⟩
  obtain ⟨rfl,rfl⟩ := B.copy_injective he
  rw [rect_unique hj' hj]

end Slice
end PlanarTiling.Shift
