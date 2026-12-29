import PlanarTiling.Local

/-! Uniform separation and covering radius, independent of the complement.
For separation use a compact positive-measure core and a small open
neighborhood, also when the original tile is only Lebesgue measurable. -/
noncomputable section
open Set MeasureTheory Metric Filter
namespace PlanarTiling

theorem uniform_gap {Ω : Region} (ha : Admissible Ω) :
    ∃ r : ℝ, 0 < r ∧ ∀ Λ : Region, Covers Ω Λ →
      ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → r ≤ dist a b := by
  obtain ⟨A,hA,hm,he⟩ := ha.2.1.exists_measurable_subset_ae_eq
  have hpos : 0 < volume A := by rw [measure_congr he]; exact ha.2.2
  obtain ⟨K,hKA,hK,hKp⟩ := hm.exists_lt_isCompact_of_ne_top
    (ha.1.subset hA).measure_lt_top.ne hpos
  obtain ⟨U,hKU,hU,hvol⟩ := hK.exists_isOpen_lt_of_lt (μ := volume) _
    (ENNReal.lt_add_right hK.measure_lt_top.ne hKp.ne')
  obtain ⟨r,hr,hUr⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨r,hr,?_⟩
  intro Λ hc a h₁ b h₂ h
  by_contra! hnr
  let f := fun c : Plane => (fun x : Plane => x-c) ⁻¹' K
  have hm' (c : Plane) : NullMeasurableSet (f c) volume :=
    hK.measurableSet.nullMeasurableSet.preimage (plane_translate c).quasiMeasurePreserving
  have hv (c : Plane) : volume (f c) = volume K :=
    (plane_translate c).measure_preimage hK.measurableSet.nullMeasurableSet
  have hs : f a ∪ f b ⊆ (fun x : Plane => x-a) ⁻¹' U := by
    intro x hx
    rcases hx with hx|hx
    · exact hKU hx
    · apply hUr
      exact Metric.mem_thickening_iff.mpr ⟨x-b,hx,by rw [dist_comm] at hnr; simpa [dist_eq_norm] using hnr⟩
  have hd : AEDisjoint volume (f a) (f b) := by
    apply measure_mono_null _ (tile_disjoint hc h₁ h₂ h)
    exact fun _ hx => ⟨hA (hKA hx.1),hA (hKA hx.2)⟩
  have hu := measure_mono (μ := volume) hs
  rw [measure_union₀ (hm' b) hd,hv a,hv b,
    (plane_translate a).measure_preimage hU.nullMeasurableSet] at hu
  exact hvol.not_ge hu

theorem relative_dense {Ω : Region} (ha : Admissible Ω) :
    ∃ R : ℝ, 0 < R ∧ ∀ Λ : Region, Covers Ω Λ →
      ∀ x : Plane, ∃ a ∈ Λ, dist x a < R := by
  obtain ⟨r,hsub⟩ := (Metric.isBounded_iff_subset_ball (0:Plane)).mp ha.1
  refine ⟨|r|+1,by positivity,?_⟩
  intro Λ hc x
  by_contra h
  have hp : 0 < volume (ball x 1) :=
    isOpen_ball.measure_pos volume ⟨x,mem_ball_self zero_lt_one⟩
  apply hp.ne'
  apply measure_mono_null _ (ae_iff.mp hc.2)
  intro y hy hu
  obtain ⟨a,⟨ha',ha''⟩,_⟩ := hu
  have hya : dist y a < r := by simpa [mem_ball,dist_eq_norm] using hsub ha''
  have hxy : dist x y < 1 := by rw [dist_comm]; exact hy
  exact h ⟨a,ha',by linarith [dist_triangle x y a,le_abs_self r]⟩

end PlanarTiling
