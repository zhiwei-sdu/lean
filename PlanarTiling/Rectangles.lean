import PlanarTiling.Geometry

/-! A finite union of nonempty half-open rectangles with quadratic vertices.
Empty rectangles are removed before enumeration. -/

noncomputable section
open Set
namespace PlanarTiling
open Masks

theorem Quadratic.rat (r : ℚ) : Quadratic (r:ℝ) :=
  ⟨r, 0, by simp⟩

theorem Quadratic.nat (n : ℕ) : Quadratic (n:ℝ) :=
  ⟨n, 0, by simp⟩

theorem Quadratic.add {x y : ℝ} (hx : Quadratic x) (hy : Quadratic y) :
    Quadratic (x + y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  exact ⟨a+c,b+d,by push_cast; ring⟩

theorem q_alpha : Quadratic alpha :=
  ⟨0, 1/2, by unfold alpha; push_cast; ring⟩

theorem q_shift (n : ℕ) : Quadratic (beta*n) := by
  refine ⟨0,(n:ℚ) / (2 * D * N), ?_⟩
  unfold beta alpha
  push_cast
  ring

theorem q_x (t : Bool) (n : ℕ) : Quadratic (leftX t n) ∧ Quadratic (rightX t n) := by
  have h0 : Quadratic 0 := by simpa using Quadratic.nat 0
  have h1 : Quadratic 1 := by simpa using Quadratic.nat 1
  cases t
  · exact ⟨(Quadratic.nat n).add h0, (Quadratic.nat n).add q_alpha⟩
  · exact ⟨(Quadratic.nat n).add q_alpha, (Quadratic.nat n).add h1⟩

theorem q_y (t : Bool) (n : ℕ) (j : Bool) :
    Quadratic (bottom t n j) ∧ Quadratic (topY t n j) := by
  have hh : Quadratic (height t) := by
    cases t
    · simpa [height] using Quadratic.nat 0
    · simpa [height] using Quadratic.nat 1
  have hf (m : ℕ) : Quadratic (height t + (m:ℝ)/D) := by
    apply hh.add
    simpa using Quadratic.rat ((m:ℚ)/D)
  cases j
  · refine ⟨(hf _).add (q_shift n), ?_⟩
    simpa [topY] using hf (cell t n + 1)
  · exact ⟨hf _, (hf _).add (q_shift n)⟩

theorem rectangle_union_of_family {ι : Type} [Finite ι] (Ω : Region)
    (a b c d : ι → ℝ)
    (hq : ∀ i, Quadratic (a i) ∧ Quadratic (b i) ∧ Quadratic (c i) ∧ Quadratic (d i))
    (hh : ∀ x : Plane, x ∈ Ω ↔ ∃ i, x.1 ∈ Ico (a i) (b i) ∧ x.2 ∈ Ico (c i) (d i)) :
    RectangleUnion Ω := by
  let T := {i : ι // a i < b i ∧ c i < d i}
  obtain ⟨m,⟨e⟩⟩ := Finite.exists_equiv_fin T
  let ind (j : Fin m) : ι := (e.symm j).val
  refine ⟨m, a ∘ ind, b ∘ ind, c ∘ ind, d ∘ ind, ?_, ?_⟩
  · intro j
    exact ⟨(e.symm j).property.1, (e.symm j).property.2, hq (ind j)⟩
  · ext x
    rw [hh, mem_iUnion]
    constructor
    · rintro ⟨i, hx, hy⟩
      let k : T := ⟨i, lt_of_le_of_lt hx.1 hx.2, lt_of_le_of_lt hy.1 hy.2⟩
      refine ⟨e k, ?_⟩
      simp only [Function.comp_apply, ind, Equiv.symm_apply_apply]
      exact ⟨hx,hy⟩
    · rintro ⟨j,hx,hy⟩
      exact ⟨ind j,hx,hy⟩

abbrev RectIndex := (Σ t : Bool, ↥(cols t).toFinset) × Bool

theorem star_rectangles : RectangleUnion starTile := by
  apply rectangle_union_of_family (ι := RectIndex) starTile
    (fun i => leftX i.1.1 i.1.2) (fun i => rightX i.1.1 i.1.2)
    (fun i => bottom i.1.1 i.1.2 i.2) (fun i => topY i.1.1 i.1.2 i.2)
  · rintro ⟨⟨t,n⟩,j⟩
    exact ⟨(q_x t n).1, (q_x t n).2, q_y t n j⟩
  · intro x
    constructor
    · rintro ⟨t,n,hn,hx,hy⟩
      have h := (slab_mem x t n).mpr ⟨hx,hy⟩
      let i : ↥(cols t).toFinset := ⟨n,List.mem_toFinset.mpr hn⟩
      rcases h.2 with h'|h'
      · exact ⟨(⟨t,i⟩,false),h.1,h'⟩
      · exact ⟨(⟨t,i⟩,true),h.1,h'⟩
    · rintro ⟨⟨⟨t,n⟩,j⟩,hx,hy⟩
      refine ⟨t, n, List.mem_toFinset.mp n.property, (slab_mem x t n).mp ⟨hx,?_⟩⟩
      cases j
      · exact Or.inl hy
      · exact Or.inr hy

end PlanarTiling
