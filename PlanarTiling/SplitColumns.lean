import PlanarTiling.VerticalLines

/-! In any vertical splitting, a column is monochromatic.
Two reference columns suffice to prove local finiteness. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}

open scoped Pointwise

theorem other_columns [Countable K] (hc : Covers Ω A) (hp : ParallelPaint Ω c axis)
    {a b : ↥A} (hne : c a ≠ c b) : a.val.1 - b.val.1 ∈ sliding Ω := by
  intro t
  let z : Plane := (0,t-(a.val.2-b.val.2))
  have h : a.val-b.val+z = (a.val.1-b.val.1,t) := by
    ext <;> simp [z]
  rw [← h]
  exact hp.slide_difference hc hne ((axis_zero _).mpr rfl)

theorem same_column (ha : Admissible Ω) (hc : Covers Ω A) (hp : ParallelPaint Ω c axis)
    {a b : ↥A} (he : a.val.1 = b.val.1) : c a = c b :=
  hp.same ha hc a b ((axis_zero _).mpr (sub_eq_zero.mpr he.symm))

theorem columns_local [Countable K] (ha : Admissible Ω) (hc : Covers Ω A)
    (hp : ParallelPaint Ω c axis) (hm : Mixed c) : LocFinite (cols A) := by
  classical
  obtain ⟨a,b,hne⟩ := hm
  have hf : ({a.val.1,b.val.1} : Set ℝ).Finite := by simp
  apply ((sliding_local ha).add_finite hf).mono
  rintro _ ⟨p,hp',rfl⟩
  let g : ↥A := ⟨p,hp'⟩
  by_cases he : c g = c a
  · exact ⟨_,other_columns hc hp (a := g) (b := b) (he ▸ hne),_,by simp,
      sub_add_cancel g.val.1 b.val.1⟩
  exact ⟨_,other_columns hc hp he,_,by simp,sub_add_cancel g.val.1 a.val.1⟩

theorem split_columns (ha : Admissible Ω) (hs : Splits Ω axis) :
    ∃ A, Covers Ω A ∧ LocFinite (cols A) := by
  obtain ⟨_,A,hc,c,hm,hp⟩ := hs
  exact ⟨A,hc,columns_local ha hc hp hm⟩

end PlanarTiling.Project
