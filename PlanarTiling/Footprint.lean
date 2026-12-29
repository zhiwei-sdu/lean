import PlanarTiling.RotateSplit

/-! The measurable horizontal footprint of a Borel tile. A vertical
section with zero length can be discarded on almost every line,
simultaneously for all centres of a fixed complement. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}

def foot (Ω : Region) : Set ℝ := {x | Strip.height Ω x ≠ 0}

theorem height_meas (hm : MeasurableSet Ω) : Measurable (Strip.height Ω) :=
  measurable_measure_prodMk_left hm

theorem foot_meas (hm : MeasurableSet Ω) : MeasurableSet (foot Ω) :=
  ((height_meas hm) (measurableSet_singleton 0)).compl

theorem foot_pos (hm : MeasurableSet Ω) (ha : Admissible Ω) :
    0 < volume (foot Ω) := by
  apply pos_of_ne_zero
  intro h
  apply Strip.height_nonzero hm ha.2.2
  exact ae_iff.mpr h

theorem foot_iff : x ∈ foot Ω ↔ ∃ᵐ y : ℝ ∂volume, (x,y) ∈ Ω :=
  frequently_ae_iff.symm

theorem foot_subset (Ω : Region) : foot Ω ⊆ cols Ω := by
  intro x hx
  obtain ⟨y,hy⟩ := (foot_iff.mp hx).exists
  exact ⟨(x,y),hy,rfl⟩

theorem foot_bounded (ha : Admissible Ω) : Bornology.IsBounded (foot Ω) :=
  (ha.1.isCompact_closure.image continuous_fst).isBounded.subset
    ((foot_subset Ω).trans (image_mono subset_closure))

theorem line_hit (a : Plane) (x : ℝ) :
    x-a.1 ∈ foot Ω ↔ ∃ᵐ y : ℝ ∂volume, (x,y)-a ∈ Ω := by
  rw [foot_iff]
  constructor
  · intro h he
    apply h
    filter_upwards [(measurePreserving_sub_right volume (-a.2)).quasiMeasurePreserving.ae he]
      with y hy
    change (x-a.1,(y - -a.2)-a.2) ∉ Ω at hy
    rwa [sub_neg_eq_add,add_sub_cancel_right] at hy
  · intro h he
    exact h ((measurePreserving_sub_right volume a.2).quasiMeasurePreserving.ae he)

theorem hits_foot (Ω : Region) (a : Plane) :
    ∀ᵐ x : ℝ ∂volume, ∀ᵐ y : ℝ ∂volume, (x,y)-a ∈ Ω → x-a.1 ∈ foot Ω := by
  apply Eventually.of_forall
  intro x
  by_cases h : x-a.1 ∈ foot Ω
  · exact Eventually.of_forall fun _ _ => h
  have h' := not_frequently.mp (mt (line_hit a x).mpr h)
  exact h'.mono fun _ hn he => (hn he).elim

end PlanarTiling.Project
