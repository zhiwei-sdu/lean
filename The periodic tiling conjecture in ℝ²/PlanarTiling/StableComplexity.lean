import PlanarTiling.StableProjection

/-! Stable components have FLC. Anchoring is carried out only
modulo the common horizontal period. This keeps the projection
fixed while confining one endpoint to a compact interval. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}
variable {Z : Set ℝ} {t : ℝ} {I : Type*} {d₀ : I → ℝ}

open scoped Pointwise

theorem anchor_pair (hr : Repeats (cols A) t) (ht : 0 < t) (hT : Repeats T t)
    {v : Plane} (hv : v ∈ part A T - part A T) :
    ∃ q a b : Plane, cols (recenter A q) = cols A ∧
      a ∈ part (recenter A q) T ∧ b ∈ part (recenter A q) T ∧
      b ∈ Icc (0:ℝ) t ×ˢ ({0} : Set ℝ) ∧ v = a-b := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hv
  obtain ⟨n,hn,_⟩ := Strip.offset_unique ht b.1
  let q : Plane := (-(n*t),b.2)
  have h (p : Plane) (hp : p ∈ part A T) : p-q ∈ part (recenter A q) T :=
    ⟨⟨p,hp.1,rfl⟩,by simpa only [q,Prod.fst_sub,sub_neg_eq_add] using (hT.int _ n).mp hp.2⟩
  refine ⟨q,a-q,b-q,recenter_cols_eq ?_,h _ ha,h _ hb,?_,by abel⟩
  · intro x
    change x ∈ _ ↔ x + -(n*t) ∈ _
    simpa only [Int.cast_neg,neg_mul] using hr.int x (-n)
  exact ⟨by simpa only [q,Prod.fst_sub,sub_neg_eq_add] using Ico_subset_Icc_self hn,
    by simp [q]⟩

theorem StableProjection.component_flc (H : StableProjection A) (ha : Admissible Ω)
    (hm : MeasurableSet Ω) (hc : Covers Ω A) (hl : LocFinite (cols A)) (ht : 0 < t)
    (hr : Repeats (cols A) t) (hT : T ∈ Large Ω (cols A)) (hT' : Repeats T t) :
    FLC (part A T) := by
  classical
  intro W hw
  have hh : ∃ s : Finset Plane, ∀ p ∈ ((part A T - part A T) ∩ W), ∃ v ∈ s, p = v := by
    apply finite_tests
    intro u v hv
    choose q a b h₁ h₂ h₃ h₄ h₅ using fun n => anchor_pair hr ht hT' (hv n).1
    obtain ⟨p,_,hp⟩ := compact_limit hw.isCompact_closure u v
      (Eventually.of_forall fun n => subset_closure (hv n).2)
    obtain ⟨z,_,hz⟩ := compact_limit (isCompact_Icc.prod isCompact_singleton) u b
      (Eventually.of_forall h₄)
    have he : Tendsto a (u : Filter (Finset Plane)) (𝓝 (p+z)) :=
      (hp.add hz).congr (fun n => by simp [h₅])
    have he' := fixed_pair (C := fun n => recenter A (q n)) ha hm hl
      (Eventually.of_forall fun n => hc.recenter (q n))
      (Eventually.of_forall fun n => (h₁ n).subset) (H u q h₁) hT h₂ h₃ he hz
    refine ⟨p,?_⟩
    filter_upwards [he'] with n hn
    rw [h₅ n,hn,add_sub_cancel_right]
  obtain ⟨s,hs⟩ := hh
  apply s.finite_toSet.subset
  intro p hp
  obtain ⟨q,hq,rfl⟩ := hs p hp
  exact hq

end PlanarTiling.Project
