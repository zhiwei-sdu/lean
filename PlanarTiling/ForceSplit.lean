import PlanarTiling.SplitDirections

/-! A complement lacking FLC forces a nontrivial splitting in
a limit of its translates. The new complement may be different. -/
noncomputable section
namespace PlanarTiling.Sites
open Set Function Metric Filter Topology MeasureTheory
variable {X : Type*} {l : Filter X} {u : Ultrafilter X} {B : X → Region}
    {A Ω : Region} {m : X → ↥A → Plane}

open scoped Pointwise

theorem Tracks.split_or_rigid [l.NeBot] (H : Tracks l A B m) (ha : Admissible Ω)
    (hc : ∀ᶠ n in l, Covers Ω (B n)) (he : Clean l m) :
    (∃ d ≠ 0, ∃ c : ↥A → Bool, Mixed c ∧ ParallelPaint Ω c d) ∨
      ∀ a b : ↥A, ∀ᶠ n in l, m n a-m n b = a.val-b.val := by
  classical
  by_cases hs : Mixed (color l m)
  · obtain ⟨d,hd,hp,_⟩ := limiting_displacements H ha hc he
    obtain ⟨a,b,hne⟩ := hs
    let f := fun k => decide (k = color l m a)
    exact Or.inl ⟨d,hd,f ∘ color l m,⟨a,b,by simp [f,hne.symm]⟩,hp.recolor f⟩
  right
  intro a b
  have h : color l m a = color l m b := by_contra fun hn => hs ⟨a,b,hn⟩
  filter_upwards [color_eq.mp h] with n hn
  unfold error at hn
  rw [sub_eq_sub_iff_add_eq_add] at hn ⊢
  exact (add_comm _ _).trans hn.symm

theorem split_of_nonflc (ha : Admissible Ω) (hc : Covers Ω A) (hn : ¬ FLC A) :
    ∃ d, Splits Ω d := by
  classical
  by_contra h
  apply hn
  intro W hw
  have hh : ∃ t : Finset Plane, ∀ p ∈ ((A-A) ∩ W), ∃ q ∈ t, p = q := by
    apply finite_tests
    intro u v hv
    obtain ⟨p,_,hp⟩ := compact_limit hw.isCompact_closure u v
      (Eventually.of_forall fun n => subset_closure (hv n).2)
    choose C hC h₀ h₁ using fun n => show ∃ D, Covers Ω D ∧ 0 ∈ D ∧ v n ∈ D from by
      obtain ⟨a,ha',b,hb,he⟩ := (hv n).1
      rw [← he]
      exact difference_mem hc ha' hb
    have h' : ∀ᶠ n in (u : Filter (Finset Plane)), Covers Ω (C n) := Eventually.of_forall hC
    obtain ⟨hA,m,H⟩ := compact_tilings ha h'
    rcases H.split_or_rigid ha h' (clean_ultra u m) with ⟨d,hd,c,hm,hs⟩|hr
    · exact (h ⟨d,hd,_,hA,c,hm,hs⟩).elim
    let a : ↥(limit (u : Filter (Finset Plane)) C) :=
      ⟨0,fun _ => 0,Eventually.of_forall h₀,tendsto_const_nhds⟩
    let b : ↥(limit (u : Filter (Finset Plane)) C) := ⟨p,v,Eventually.of_forall h₁,hp⟩
    refine ⟨p,?_⟩
    filter_upwards [hr b a,H.unique ha h' a (f := fun _ => 0)
      (Eventually.of_forall h₀) tendsto_const_nhds,H.unique ha h' b (Eventually.of_forall h₁) hp]
      with n he he₀ he₁
    change m n b-m n a = p-0 at he
    rwa [he₀,he₁,sub_zero,sub_zero] at he
  obtain ⟨t,ht⟩ := hh
  apply t.finite_toSet.subset
  intro p hp
  obtain ⟨q,hq,rfl⟩ := ht p hp
  exact hq

end PlanarTiling.Sites
