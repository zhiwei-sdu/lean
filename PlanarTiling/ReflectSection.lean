import PlanarTiling.PackedLength

/-! Reflection of a periodic translation set preserves the tiling
of a measurable section. Translate a putative overlap back to
the original packing, then compare lengths in one period. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}
variable {Z : Set ℝ} {t : ℝ} {I : Type*} {d₀ : I → ℝ}

theorem Pack.reflect [Countable I] (hp : Pack U (liftZ d₀ t)) :
    Pack U (liftZ (-d₀) t) := by
  unfold Pack
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  let u := liftZ d₀ t (negIndex I i)
  let v := liftZ d₀ t (negIndex I j)
  filter_upwards [(measurePreserving_sub_right volume (-(u+v))).quasiMeasurePreserving.ae hp]
    with y hy hi hj
  rw [neg_lift] at hi hj
  change y - -u ∈ U at hi
  change y - -v ∈ U at hj
  have he : negIndex I i = negIndex I j := by
    apply hy
    · change y - -(u+v) - u ∈ U
      rwa [show y - -(u+v) - u = y - -v by abel]
    change y - -(u+v) - v ∈ U
    rwa [show y - -(u+v) - v = y - -u by abel]
  simpa [negIndex] using congrArg (negIndex I) he

theorem Sections.reverse (h : Sections U Z) (hm : MeasurableSet U)
    (hl : LocFinite Z) (ht : 0 < t) (hp : Repeats Z t) :
    ∀ᵐ y ∂volume, ∃ z ∈ Z, y+z ∈ U := by
  letI := (baseZ_finite hl t).fintype
  let d₀ := fun a : ↥(baseZ Z t) => a.val
  have he : range (liftZ d₀ t) = Z := hp.baseZ_range ht
  have hi : Injective (liftZ d₀ t) := baseZ_injective Z ht
  have hn : ∀ i, liftZ d₀ t i ∈ Z := fun i => he.subset (mem_range_self _)
  have hsize := (h.pack hi hn).reflect.size hm ht
  rw [h.size hm ht hi he] at hsize
  have heq : occupied U (-d₀) t =ᶠ[ae volume] Ico 0 t := by
    apply ae_eq_of_subset_of_measure_ge (fun _ hx => hx.1) _ (occupied_meas hm _ _).nullMeasurableSet
    · rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
    · rw [hsize,Real.volume_Ico,sub_zero]
  filter_upwards [ae_all_iff.mpr fun n : ℤ =>
    (measurePreserving_sub_right volume (-(n*t))).quasiMeasurePreserving.ae heq] with y hy
  obtain ⟨n,hyn,_⟩ := Strip.offset_unique ht y
  have eq := hy n
  rw [sub_neg_eq_add] at eq
  have hh : y+n*t ∈ occupied U (-d₀) t := (Iff.of_eq eq).mpr hyn
  obtain ⟨j,hj⟩ := hh.2
  rw [neg_lift,sub_neg_eq_add,add_right_comm] at hj
  refine ⟨_,(hp.int _ n).mp (hn (negIndex _ j)),?_⟩
  rwa [← add_assoc]

end PlanarTiling.Project
