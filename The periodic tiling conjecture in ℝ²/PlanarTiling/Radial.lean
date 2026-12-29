import PlanarTiling.LineTests

/-! Attainable differences are locally finite on any line through
the origin. A generic affine line need not enjoy this property. -/
noncomputable section
namespace PlanarTiling.Sites
open Set Function Metric Filter Topology MeasureTheory
variable {X : Type*} {l : Filter X} {u : Ultrafilter X} {B : X → Region}
    {A Ω : Region} {m : X → ↥A → Plane}

open Ray
variable {d e p q : Plane}

theorem transverse_zero (hd : d ≠ 0) (he : det e d ≠ 0)
    (hp : det d p = 0) (hq : det e p = 0) : p = 0 := by
  obtain ⟨a,rfl⟩ := PlanarTiling.parallel hd hp
  rw [det_smul] at hq
  rw [(mul_eq_zero.mp hq).resolve_right he,zero_smul]

theorem finite_radial (ha : Admissible Ω) (R : ℝ) (hd : d ≠ 0) :
    {p ∈ short Ω R | det d p = 0}.Finite := by
  classical
  suffices ∃ t : Finset Plane, ∀ p ∈ short Ω R, det d p = 0 → p ∈ t by
    obtain ⟨t,ht⟩ := this
    exact t.finite_toSet.subset fun p hp => ht _ hp.1 hp.2
  have hh : ∃ t : Finset Plane, ∀ p ∈ {p ∈ short Ω R | det d p = 0},
      ∃ q ∈ t, p = q := by
    apply finite_tests
    intro u v hv
    obtain ⟨p,_,hp⟩ := compact_limit (short_compact ha R) u v
      (Eventually.of_forall fun n => (hv n).1)
    have hdp : det d p = 0 := tendsto_nhds_unique
      (((continuous_det d).tendsto p).comp hp)
      (tendsto_const_nhds.congr (fun n => (hv n).2.symm))
    obtain ⟨_,e,_,he,he'⟩ := anchored_motion ha
      (Eventually.of_forall fun n => (hv n).1.1) hp
    refine ⟨p,?_⟩
    by_cases hn : det e d = 0
    · apply he'
      obtain ⟨a,rfl⟩ := PlanarTiling.parallel hd hdp
      rw [det_smul,hn,mul_zero]
    filter_upwards [he] with n hn'
    exact sub_eq_zero.mp (transverse_zero hd hn
      (by rw [det_sub,(hv n).2,hdp,sub_zero]) hn')
  obtain ⟨t,ht⟩ := hh
  refine ⟨t,fun p hp he => ?_⟩
  obtain ⟨q,hq,rfl⟩ := ht p ⟨hp,he⟩
  exact hq

theorem radial_local (ha : Admissible Ω) (hd : d ≠ 0) :
    LocFinite {p ∈ attainable Ω | det d p = 0} := by
  intro W hw
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_closedBall (0:Plane)).mp hw
  exact (finite_radial ha r hd).subset fun _ hp => ⟨⟨hp.1.1,hr hp.2⟩,hp.1.2⟩

end PlanarTiling.Sites
