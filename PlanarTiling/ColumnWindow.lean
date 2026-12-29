import PlanarTiling.ColumnTrace

/-! Finite formulas near each height for counts on one vertical line. -/
noncomputable section
namespace PlanarTiling.Splice
open PlanarTiling
open Set MeasureTheory Masks Function Mixed Cycle Corner Filter Topology
open scoped Pointwise
variable {Λ : Region} {x y : ℝ} {p q u v : Plane}
variable {t s : Bool} {a b : Plane}

theorem right_step (a y u : ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), bit (a ≤ y+r-u) = bit (a ≤ y-u) := by
  by_cases h : a ≤ y-u
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    rw [bit_yes h,bit_yes (by linarith : a ≤ y+r-u)]
  filter_upwards [Ioo_mem_nhdsGT (show 0 < a+u-y by linarith)] with r hr
  rw [bit_no h,bit_no (by linarith [hr.2] : ¬a ≤ y+r-u)]

theorem right_interval {a b : ℝ} (h : a ≤ b) (y u : ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), bit (y+r-u ∈ Ico a b) = bit (y-u ∈ Ico a b) := by
  filter_upwards [right_step a y u,right_step b y u] with r hr hs
  rw [split_interval h,split_interval h,hr,hs]

def PieceDelta (Λ : Region) (t : Bool) (x y : ℝ) (i : Col t × Bool) : ℤ :=
  bit (((x-i.1.val,y-bottom t i.1.val i.2):Plane) ∈ Λ) -
  bit (((x-i.1.val,y-topY t i.1.val i.2):Plane) ∈ Λ)

theorem piece_window (hc : Covers starTile Λ) (t : Bool) (x y : ℝ) (i : Col t × Bool) :
    ∃ S : Finset Plane,
      (∀ z ∈ Icc (y-1) (y+1), bit (HitPiece Λ t x z i) =
        ∑ a ∈ S, bit (z-a.2 ∈ piece t i.1.val i.2)) ∧
      (∀ u ∈ Icc (bottom t i.1.val i.2) (topY t i.1.val i.2),
        bit (((x-i.1.val,y-u):Plane) ∈ Λ) = ∑ a ∈ S, bit (y-u = a.2)) := by
  classical
  let l := bottom t i.1.val i.2
  let r := topY t i.1.val i.2
  let W : Region := {x-i.1.val} ×ˢ Icc (y-1-r) (y+1-l)
  have hb : Bornology.IsBounded W := (Bornology.isBounded_singleton).prod isCompact_Icc.isBounded
  let S := (centers_finite star_admissible hc hb).toFinset
  have mem (a : Plane) : a ∈ S ↔ a ∈ Λ ∧ a.1 = x-i.1.val ∧ a.2 ∈ Icc (y-1-r) (y+1-l) :=
    Set.Finite.mem_toFinset _
  refine ⟨S,?_,?_⟩
  · intro z hz
    apply sum_exclusive
    · constructor
      · rintro ⟨a,ha,he,hz'⟩
        change l ≤ z-a.2 ∧ z-a.2 < r at hz'
        exact ⟨a,(mem _).mpr ⟨ha,by linarith,by constructor <;> linarith [hz.1,hz.2]⟩,hz'⟩
      rintro ⟨a,ha,hz'⟩
      obtain ⟨ha,he,_⟩ := (mem _).mp ha
      exact ⟨a,ha,by linarith,hz'⟩
    intro a ha b hb ha' hb'
    obtain ⟨ha,he,_⟩ := (mem _).mp ha
    obtain ⟨hb,hf,_⟩ := (mem _).mp hb
    exact (hits_unique (x := x) (y := z) (n := i.1) (m := i.1) hc ha hb
      ⟨by linarith,into_band ha'⟩ ⟨by linarith,into_band hb'⟩).1
  intro u hu
  change l ≤ u ∧ u ≤ r at hu
  apply sum_exclusive
  · constructor
    · intro hm
      exact ⟨_,(mem _).mpr ⟨hm,rfl,by change y-u ∈ _; constructor <;> linarith⟩,rfl⟩
    rintro ⟨a,ha,he⟩
    have H := (mem _).mp ha
    rw [show ((x-i.1.val,y-u):Plane) = a from Prod.ext H.2.1.symm he]
    exact H.1
  intro a ha b hb ha' hb'
  exact Prod.ext (((mem _).mp ha).2.1.trans ((mem _).mp hb).2.1.symm) (ha'.symm.trans hb')

end PlanarTiling.Splice
