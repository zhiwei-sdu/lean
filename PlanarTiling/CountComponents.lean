import PlanarTiling.CommonColumn

/-! A uniform point-count bound in any closed ball also controls
the total number of unbounded projection components. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}

theorem window_count (ha : Admissible Ω) (R : ℝ) :
    ∃ n : ℕ, ∀ A, Covers Ω A → ∀ x, (A ∩ closedBall x R).ncard ≤ n := by
  classical
  obtain ⟨δ,hδ,hg⟩ := uniform_gap ha
  obtain ⟨T,ht,hT⟩ := totallyBounded_iff.mp (isCompact_closedBall (0:Plane) R).totallyBounded
    (δ/2) (half_pos hδ)
  refine ⟨T.ncard,?_⟩
  intro A hc p
  have hx (x : Plane) (h : x ∈ A ∩ closedBall p R) : ∃ z ∈ T, dist (x-p) z < δ/2 := by
    have hh : x-p ∈ closedBall (0:Plane) R := by
      rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
      exact h.2
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hT hh)
    obtain ⟨hz',h'⟩ := mem_iUnion.mp hz
    exact ⟨z,hz',h'⟩
  choose! f hf he using hx
  refine ncard_le_ncard_of_injOn f hf ?_ ht
  intro x hx y hy heq
  by_contra hn
  have h₁ := he x hx
  rw [heq] at h₁
  have h₂ := dist_triangle (x-p) (f y) (y-p)
  rw [dist_sub_right,dist_comm (f y)] at h₂
  linarith [he y hy,hg A hc x hx.1 y hy.1 hn]

theorem long_count (ha : Admissible Ω) (hm : MeasurableSet Ω) :
    ∃ n : ℕ, ∀ A, Covers Ω A → (Large Ω (cols A)).Finite ∧
      (Large Ω (cols A)).ncard ≤ n := by
  classical
  obtain ⟨R,_,h⟩ := dense_parts ha hm
  obtain ⟨n,hn⟩ := window_count ha R
  refine ⟨n,?_⟩
  intro A hc
  let W := A ∩ closedBall 0 R
  have hf : W.Finite := (hc.locFinite ha) _ isBounded_closedBall
  have hs : Large Ω (cols A) ⊆ (fun p : Plane => component Ω (cols A) p.1) '' W := by
    intro T hT
    obtain ⟨p,hp,hp'⟩ := h A hc T hT 0
    exact ⟨p,⟨hp.1,mem_closedBall.mpr (by rw [dist_comm]; exact hp'.le)⟩,large_member hT hp.2⟩
  exact ⟨(hf.image _).subset hs,(ncard_le_ncard hs (hf.image _)).trans
    ((ncard_image_le hf).trans (hn A hc 0))⟩

theorem lemma82 (ha : Admissible Ω) (hm : MeasurableSet Ω) :
    (∀ A, Covers Ω A → ∀ b ∈ cols A,
      Isolated Ω (cols A) b ∨ component Ω (cols A) b ∈ Large Ω (cols A)) ∧
    (∃ t, ColumnPeriod Ω t) ∧ (SomeColumn Ω → ∃ a, UniformHeight Ω a) ∧
    ∃ n : ℕ, ∀ A, Covers Ω A → (Large Ω (cols A)).Finite ∧
      (Large Ω (cols A)).ncard ≤ n :=
  ⟨fun _ hc _ hb => column_cases ha hm hc hb,column_period ha hm,
    uniform_of_some ha hm,long_count ha hm⟩

end PlanarTiling.Project
