import PlanarTiling.AnchoredMotion

/-! A finite-subcover principle for arbitrary tests. No openness
of the tests is needed, since a test passes on an ultrafilter tail
and not just at the limit. -/
noncomputable section
namespace PlanarTiling.Sites
open Set Function Metric Filter Topology MeasureTheory
variable {X : Type*} {l : Filter X} {u : Ultrafilter X} {B : X → Region}
    {A Ω : Region} {m : X → ↥A → Plane}

theorem finite_tests {I : Type*} {Y : Type*} {S : Set Y} {P : I → Y → Prop}
    (h : ∀ (u : Ultrafilter (Finset I)) (v : Finset I → Y), (∀ n, v n ∈ S) →
      ∃ i, ∀ᶠ n in (u : Filter (Finset I)), P i (v n)) :
    ∃ t : Finset I, ∀ y ∈ S, ∃ i ∈ t, P i y := by
  classical
  by_contra! hn
  choose v hv he using hn
  let u : Ultrafilter (Finset I) := Ultrafilter.of atTop
  obtain ⟨i,hi⟩ := h u v hv
  obtain ⟨n,hn',ht⟩ := (hi.and ((eventually_ge_atTop ({i} : Finset I)).filter_mono
    (Ultrafilter.of_le _))).exists
  exact he n i (ht (Finset.mem_singleton_self i)) hn'

theorem attainable_closed (ha : Admissible Ω) : IsClosed (attainable Ω) := by
  rw [isClosed_iff_ultrafilter]
  intro p v hp hv
  exact (anchored_motion (v := id) (u := v) (p := p) ha hv (tendsto_id.mono_right hp)).1

def short (Ω : Region) (R : ℝ) : Region := attainable Ω ∩ closedBall 0 R

theorem short_compact (ha : Admissible Ω) (R : ℝ) : IsCompact (short Ω R) :=
  (isCompact_closedBall _ _).inter_left (attainable_closed ha)

structure Line where
  point : Plane
  dir : Plane
  nz : dir ≠ 0

def Line.Contains (L : Line) (p : Plane) : Prop := det L.dir (p-L.point) = 0

theorem finite_lines (ha : Admissible Ω) (R : ℝ) :
    ∃ t : Finset Line, ∀ p ∈ short Ω R, ∃ L ∈ t, L.Contains p := by
  apply finite_tests
  intro u v hv
  obtain ⟨p,_,hp⟩ := compact_limit (short_compact ha R) u v (Eventually.of_forall hv)
  obtain ⟨_,d,hd,he,_⟩ := anchored_motion ha (Eventually.of_forall fun n => (hv n).1) hp
  exact ⟨⟨p,d,hd⟩,he⟩

end PlanarTiling.Sites
