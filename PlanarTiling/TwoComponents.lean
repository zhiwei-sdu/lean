import PlanarTiling.LongComponents

/-! A nearby auxiliary column in another unbounded component
converts a same-component difference to two cross differences. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}

open scoped Pointwise

def TwoLong (Ω : Region) (S : Set ℝ) : Prop :=
  ∃ T ∈ Large Ω S, ∃ U ∈ Large Ω S, T ≠ U

theorem TwoLong.other (h : TwoLong Ω S) (x : ℝ) : ∃ T ∈ Large Ω S, x ∉ T := by
  obtain ⟨T,hT,U,hU,hn⟩ := h
  by_cases hx : x ∈ T
  · exact ⟨U,hU,fun hy => disjoint_left.mp (large_disjoint hT hU hn) hx hy⟩
  exact ⟨T,hT,hx⟩

theorem component_cross (hm : MeasurableSet Ω) (hc : Covers Ω A) (ha : a ∈ cols A)
    (hb : b ∈ cols A) (hn : b ∉ component Ω (cols A) a) : a-b ∈ sliding Ω :=
  (component_block _ _ _).across hm hc (member_self _ ha) hb hn

theorem lemma81 (ha : Admissible Ω) (hm : MeasurableSet Ω) (hc : Covers Ω A)
    (hab : ∃ a ∈ cols A, ∃ b ∈ cols A, b ∉ component Ω (cols A) a) :
    LocFinite (cols A) ∧ LocFinite {t : ℝ | ∃ a ∈ cols A, ∃ b ∈ cols A,
      b ∉ component Ω (cols A) a ∧ t = a-b} := by
  constructor
  · obtain ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,hne⟩ := hab
    have h := (component_block Ω (cols A) p.1).slide hm hc
    apply columns_local ha hc h
    refine ⟨⟨p,hp⟩,⟨q,hq⟩,fun he => hne ?_⟩
    apply (mark_iff (A := A) (T := component Ω (cols A) p.1) (a := ⟨q,hq⟩)).mp
    rw [← he]
    exact mark_iff.mpr (member_self _ (col_mem (A := A) ⟨p,hp⟩))
  apply (sliding_local ha).mono
  rintro _ ⟨a,ha',b,hb,hn,rfl⟩
  exact component_cross hm hc ha' hb hn

theorem cor83 (ha : Admissible Ω) (hm : MeasurableSet Ω) (hc : Covers Ω A)
    (h : TwoLong Ω (cols A)) : FLC (cols A) := by
  obtain ⟨R,hr,he⟩ := edge_bound ha
  intro W hw
  obtain ⟨r,hr',hW⟩ := hw.subset_ball_lt 0 0
  have hf := sliding_local ha (ball 0 (r+R)) isBounded_ball
  apply (hf.union (hf.sub hf)).subset
  rintro _ ⟨⟨a,ha',b,hb,rfl⟩,hw'⟩
  have hd : dist a b < r := by simpa [mem_ball,dist_eq_norm] using hW hw'
  by_cases hn : b ∈ component Ω (cols A) a
  · obtain ⟨T,hT,ht⟩ := h.other a
    obtain ⟨z,hz,hz'⟩ := dense_long he hT a
    have hz₁ := (large_block hT).1 hz
    have hz₂ : z ∉ component Ω (cols A) a :=
      fun h' => ht ((large_block hT).contains hz (component_back ha' h'))
    have hz₃ : z ∉ component Ω (cols A) b := by rwa [component_eq ha' hn]
    right
    refine ⟨a-z,⟨component_cross hm hc ha' hz₁ hz₂,?_⟩,b-z,
      ⟨component_cross hm hc hb hz₁ hz₃,?_⟩,by abel⟩
    · rw [mem_ball,dist_zero_right,← dist_eq_norm]; linarith
    rw [mem_ball,dist_zero_right,← dist_eq_norm]
    linarith [dist_triangle b a z,dist_comm a b]
  left
  exact ⟨component_cross hm hc ha' hb hn,ball_subset_ball (by linarith) (hW hw')⟩

end PlanarTiling.Project
