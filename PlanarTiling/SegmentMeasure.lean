import PlanarTiling.SegmentPartition

/-! Tests by arbitrary Borel sets on the quotient, with Borel rather than
completed area measure as the target measurable structure. -/
noncomputable section
namespace PlanarTiling.Splice
open Set MeasureTheory Function Corner
variable {Λ : Region} {u v : Plane} {ι κ : Type}

scoped instance borelTor (a b : Plane) : MeasurableSpace (Tor a b) := borel _
scoped instance torBorel (a b : Plane) : BorelSpace (Tor a b) := ⟨rfl⟩

theorem projection_measurable (u v : Plane) : Measurable (proj u v) :=
  (show Continuous (proj u v) from QuotientAddGroup.continuous_mk).measurable

theorem vertical_measurable (p : Plane) : Measurable (vertical p) :=
  (measurable_const.prodMk measurable_id).const_add p

def lineMap (u v p : Plane) := proj u v ∘ vertical p

theorem lineMap_measurable (u v p : Plane) : Measurable (lineMap u v p) :=
  (projection_measurable u v).comp (vertical_measurable p)

def verticalMeasure (u v : Plane) (p : ι → Plane) (A : ι → Set ℝ) : Measure (Tor u v) :=
  Measure.sum fun i => (volume.restrict (A i)).map (lineMap u v (p i))

variable {p : ι → Plane} {q : κ → Plane} {A : ι → Set ℝ} {B : κ → Set ℝ}

theorem vertical_apply {E : Set (Tor u v)} (hE : MeasurableSet E) :
    verticalMeasure u v p A E =
      ∑' i, volume ((lineMap u v (p i)) ⁻¹' E ∩ A i) := by
  rw [verticalMeasure,Measure.sum_apply _ hE]
  refine tsum_congr fun i => ?_
  rw [Measure.map_apply (lineMap_measurable ..) hE,
    Measure.restrict_apply (hE.preimage (lineMap_measurable ..))]

theorem shadow_inter (E : Set (Tor u v)) :
    Shadow u v p (fun i => lineMap u v (p i) ⁻¹' E ∩ A i) = E ∩ Shadow u v p A := by
  ext g
  constructor
  · rintro ⟨i,y,⟨he,hy⟩,rfl⟩
    exact ⟨he,i,y,hy,rfl⟩
  rintro ⟨he,i,y,hy,rfl⟩
  exact ⟨i,y,⟨he,hy⟩,rfl⟩

theorem Unambiguous.inter (hu : Unambiguous u v p A) (E : Set (Tor u v)) :
    Unambiguous u v p (fun i => lineMap u v (p i) ⁻¹' E ∩ A i) :=
  fun i j y z hy hz => hu i j y z hy.2 hz.2

theorem match_measures [Countable ι] [Countable κ] (ha : ∀ i, MeasurableSet (A i))
    (hb : ∀ j, MeasurableSet (B j)) (hu : Unambiguous u v p A) (hv : Unambiguous u v q B)
    (he : Shadow u v p A = Shadow u v q B) :
    verticalMeasure u v p A = verticalMeasure u v q B := by
  ext E hE
  rw [vertical_apply hE,vertical_apply hE]
  refine match_lengths (fun i => (hE.preimage (lineMap_measurable ..)).inter (ha i))
    (fun j => (hE.preimage (lineMap_measurable ..)).inter (hb j))
    (hu.inter E) (hv.inter E) ?_
  rw [shadow_inter,shadow_inter,he]

end PlanarTiling.Splice
