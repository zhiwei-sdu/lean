import PlanarTiling.LiftSegments

/-! Lemma 3.2, using the given lattice for the quotient identity and the
given centers for both templates. The proof proceeds by vertical partitions. -/
noncomputable section
namespace PlanarTiling.Splice
open Set MeasureTheory Function Corner Masks Cycle
variable {Λ : Region} {u v : Plane} {ι κ : Type}

theorem centres_finite_nonzero (hc : Covers starTile Λ) (hd : det u v ≠ 0)
    (hu : Period Λ u) (hv : Period Λ v) :
    IsFiniteMeasure (centreMeasure Λ u v) ∧ centreMeasure Λ u v ≠ 0 := by
  letI : Fintype (Centres Λ u v) := (projected_finite star_admissible hc hd hu hv).fintype
  obtain ⟨a,ha,_⟩ := (at_every_point star_admissible star_rectangles hc 0).exists
  have hn : 0 < Fintype.card (Centres Λ u v) :=
    Fintype.card_pos_iff.mpr ⟨⟨proj u v a,a,ha,rfl⟩⟩
  have he : centreMeasure Λ u v univ = Fintype.card (Centres Λ u v) := by
    rw [centreMeasure,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp
  rw [isFiniteMeasure_iff,ne_eq,← Measure.measure_univ_eq_zero,he]
  exact ⟨ENNReal.natCast_lt_top _,Nat.cast_ne_zero.mpr hn.ne'⟩

theorem columns_convolution_eq (hc : Covers starTile Λ) (hd : det u v ≠ 0)
    (hu : Period Λ u) (hv : Period Λ v) :
    convolve (centreMeasure Λ u v) (columnMeasure u v false) =
      convolve (centreMeasure Λ u v) (columnMeasure u v true) := by
  letI : Fintype (Centres Λ u v) := (projected_finite star_admissible hc hd hu hv).fintype
  rw [convolve_columns,convolve_columns]
  exact match_measures (stripBand_measurable false) (stripBand_measurable true)
    (unique_segments hc hu hv false) (unique_segments hc hu hv true)
    (same_shadow hc hd hu hv)

theorem lemma32 (hc : Covers starTile Λ) (hd : det u v ≠ 0)
    (hu : Period Λ u) (hv : Period Λ v) :
    (∃ h : ℝ, 0 < h ∧ (0,h) ∈ lattice u v) ∧
    (IsFiniteMeasure (centreMeasure Λ u v) ∧ centreMeasure Λ u v ≠ 0) ∧
    convolve (centreMeasure Λ u v) ((planarColumns false).map (proj u v)) =
      convolve (centreMeasure Λ u v) ((planarColumns true).map (proj u v)) ∧
    ∀ t, Covers (template t) Λ := by
  refine ⟨vertical_lattice hc hd hu hv,centres_finite_nonzero hc hd hu hv,?_,
    template_tilings hc ⟨u,v,hd,hu,hv⟩⟩
  rw [← columnMeasure_eq,← columnMeasure_eq]
  exact columns_convolution_eq hc hd hu hv

end PlanarTiling.Splice
