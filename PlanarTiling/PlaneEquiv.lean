import PlanarTiling.Fundamental

/-! Linear changes of coordinates. Plane uses the product norm and
product Lebesgue measure. Only preservation of null sets is needed. -/
noncomputable section
namespace PlanarTiling
open Set MeasureTheory Function

abbrev Change := Plane ≃L[ℝ] Plane

theorem volume_plane_haar : (volume : Measure Plane).IsAddHaarMeasure := by
  letI : (volume : Measure Plane).IsAddLeftInvariant := by
    constructor
    intro v
    have h := (plane_translate (-v)).map_eq
    simpa only [sub_neg_eq_add,add_comm v] using h
  exact Measure.IsAddHaarMeasure.mk

namespace Change

variable (e : Change) {Ω Λ : Region}

theorem nulls : Measure.QuasiMeasurePreserving e volume volume := by
  letI := volume_plane_haar
  letI := e.isAddHaarMeasure_map volume
  refine ⟨e.continuous.measurable,?_⟩
  let K := Classical.arbitrary (TopologicalSpace.PositiveCompacts Plane)
  have hk : 0 < volume (K : Set Plane) :=
    lt_of_lt_of_le (isOpen_interior.measure_pos volume K.interior_nonempty)
      (measure_mono interior_subset)
  intro S hS
  rw [Measure.addHaarMeasure_unique (volume : Measure Plane) K,Measure.smul_apply,
    smul_eq_mul] at hS
  rw [Measure.addHaarMeasure_unique (volume.map e) K,Measure.smul_apply,
    (mul_eq_zero.mp hS).resolve_left hk.ne',smul_zero]

theorem image (Ω : Region) : e '' Ω = e.symm ⁻¹' Ω := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
  · exact fun h => ⟨e.symm x,h,e.apply_symm_apply x⟩

theorem admissible (ha : Admissible Ω) : Admissible (e '' Ω) := by
  refine ⟨e.lipschitz.isBounded_image ha.1,?_,?_⟩
  · rw [image]
    exact ha.2.1.preimage (nulls e.symm)
  · apply pos_of_ne_zero
    intro he
    have h := (nulls e).preimage_null he
    rw [preimage_image_eq _ e.injective] at h
    exact ha.2.2.ne' h

theorem covers (h : Covers Ω Λ) : Covers (e '' Ω) (e '' Λ) := by
  refine ⟨h.1.image _,?_⟩
  filter_upwards [(nulls e.symm).ae h.2] with x hx
  obtain ⟨a,⟨ha,hb⟩,hu⟩ := hx
  refine ⟨e a,⟨mem_image_of_mem _ ha,⟨_,hb,?_⟩⟩,?_⟩
  · rw [map_sub,e.apply_symm_apply]
  · rintro _ ⟨⟨b,hb,rfl⟩,⟨z,hz,he⟩⟩
    apply congrArg e
    refine hu _ ⟨hb,?_⟩
    have he' := congrArg e.symm he
    rw [e.symm_apply_apply,map_sub,e.symm_apply_apply] at he'
    rwa [← he']

theorem tile (h : Tile Ω) : Tile (e '' Ω) := by
  obtain ⟨ha,Λ,hc⟩ := h
  exact ⟨admissible e ha,_,covers e hc⟩

end Change
end PlanarTiling
