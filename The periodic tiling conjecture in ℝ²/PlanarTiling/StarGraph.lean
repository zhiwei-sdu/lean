import PlanarTiling.ShortEdges
import PlanarTiling.NoFLC

/-! A graph-theoretic consequence of the example. One connection radius
works for all complements. The graph is connected with uniformly bounded
degrees, yet its displacement labels always form an infinite set. -/
noncomputable section
namespace PlanarTiling
open Metric Set Relation

def neighbors (S : Region) (r : ℝ) (x : Plane) : Region := {y | Near S r x y}

theorem uniform_degree {Ω : Region} (ha : Admissible Ω) (r : ℝ) :
    ∃ n : ℕ, ∀ Λ, Covers Ω Λ → ∀ x, (neighbors Λ r x).Finite ∧ (neighbors Λ r x).ncard ≤ n := by
  classical
  obtain ⟨δ,hδ,hg⟩ := uniform_gap ha
  obtain ⟨T,ht,hT⟩ := totallyBounded_iff.mp (isCompact_closedBall (0:Plane) r).totallyBounded
    (δ/2) (by positivity)
  refine ⟨T.ncard,fun Λ hc x => ?_⟩
  have hs : neighbors Λ r x ⊆ Λ ∩ ball x r :=
    fun _ hy => ⟨hy.2.1,mem_ball.mpr ((dist_comm _ _).trans_lt hy.2.2.2)⟩
  have hf := ((hc.locFinite ha) _ isBounded_ball).subset hs
  have h (y : Plane) (hy : y ∈ neighbors Λ r x) : ∃ a ∈ T, dist (y-x) a < δ/2 := by
    have hh : y-x ∈ closedBall (0:Plane) r := by
      rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
      exact (mem_ball.mp (hs hy).2).le
    obtain ⟨w,hw⟩ := mem_iUnion.mp (hT hh)
    obtain ⟨hw',h'⟩ := mem_iUnion.mp hw
    exact ⟨w,hw',mem_ball.mp h'⟩
  choose! a hm he using h
  refine ⟨hf,ncard_le_ncard_of_injOn a hm ?_ ht⟩
  intro y hy z hz eq
  by_contra hn
  have h1 := he y hy
  rw [eq] at h1
  have h2 := he z hz
  have h3 := hg Λ hc y (hs hy).1 z (hs hz).1 hn
  have h4 := dist_triangle (y-x) (a z) (z-x)
  rw [dist_sub_right,dist_comm (a z)] at h4
  linarith

theorem uniform_graph_test {Ω : Region} (ha : Admissible Ω) :
    ∃ r : ℝ, 0 < r ∧ ∃ n : ℕ, ∀ Λ, Covers Ω Λ →
      (∀ x ∈ Λ, ∀ y ∈ Λ, ReflTransGen (Near Λ r) x y) ∧
      (∀ x, (neighbors Λ r x).Finite ∧ (neighbors Λ r x).ncard ≤ n) ∧
      (FLC Λ ↔ (edgeLabels Λ r).Finite) := by
  obtain ⟨R,hR,h⟩ := relative_dense ha
  obtain ⟨n,hn⟩ := uniform_degree ha (3*R)
  refine ⟨3*R,by positivity,n,fun Λ hc => ?_⟩
  have hd : Net Λ R := h Λ hc
  exact ⟨fun _ hx _ hy => hd.connected hR hx hy,hn _ hc,
    fun he => local_edges he _,hd.flc_of_edges hR⟩

theorem star_graph :
    ∃ r : ℝ, 0 < r ∧ ∃ n : ℕ, ∀ Λ, Covers starTile Λ →
      (∀ x ∈ Λ, ∀ y ∈ Λ, ReflTransGen (Near Λ r) x y) ∧
      (∀ x, (neighbors Λ r x).Finite ∧ (neighbors Λ r x).ncard ≤ n) ∧
      (edgeLabels Λ r).Infinite := by
  obtain ⟨r,hr,n,hn⟩ := uniform_graph_test star_admissible
  refine ⟨r,hr,n,fun Λ hc => ?_⟩
  obtain ⟨ha,hb,he⟩ := hn Λ hc
  exact ⟨ha,hb,fun hf => star_no_flc Λ hc (he.mpr hf)⟩

end PlanarTiling
