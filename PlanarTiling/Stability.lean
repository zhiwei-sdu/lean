import PlanarTiling.Local

/-! A finite local pattern that occurs on a set of positive measure survives
sufficiently small perturbations of every displacement. This compact-core
argument treats non-Borel representatives and arbitrary filters. -/
noncomputable section
namespace PlanarTiling
open Set MeasureTheory Metric Filter Topology
variable {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {X ι : Type*} {l : Filter X}

theorem loss_tendsto (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ)
    {K : Set G} (hk : IsCompact K) {u : X → G} (hu : Tendsto u l (𝓝 0)) :
    Tendsto (fun n => μ (K \ ((fun x => x-u n) ⁻¹' K))) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun r hr => (not_lt_of_ge (zero_le r) hr).elim,?_⟩
  intro e he
  obtain ⟨U,hKU,hU,hvol⟩ := hk.exists_isOpen_lt_of_lt (μ := μ) _
    (ENNReal.lt_add_right hk.measure_lt_top.ne he.ne')
  obtain ⟨r,hr,hsub⟩ := hk.exists_thickening_subset_open hU hKU
  filter_upwards [Metric.tendsto_nhds.mp hu r hr] with n hn
  let B := (fun x : G => x-u n) ⁻¹' K
  have hm : MeasurableSet B := hk.measurableSet.preimage (tr _).measurable
  have hv : μ B = μ K := (tr _).measure_preimage hk.measurableSet.nullMeasurableSet
  have hs : (K \ B) ∪ B ⊆ U := by
    intro x hx
    rcases hx with h|h
    · exact hKU h.1
    · apply hsub
      exact Metric.mem_thickening_iff.mpr ⟨x-u n,h,by simpa [dist_eq_norm] using hn⟩
  have h := (measure_mono hs).trans_lt hvol
  rw [measure_union disjoint_sdiff_left hm,hv,add_comm,
    ENNReal.add_lt_add_iff_left hk.measure_lt_top.ne] at h
  exact h

theorem compact_test (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ)
    [Fintype ι] {K : Set G} (hk : IsCompact K) (hp : 0 < μ K)
    (u : ι → X → G) (hu : ∀ i, Tendsto (u i) l (𝓝 0)) :
    ∀ᶠ n in l, 0 < μ {x | x ∈ K ∧ ∀ i, x-u i n ∈ K} := by
  let E := fun (i : ι) (n : X) => K \ ((fun x => x-u i n) ⁻¹' K)
  have hsum : Tendsto (fun n => ∑ i, μ (E i n)) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finset_sum (a := fun _ : ι => (0:ENNReal))
        (f := fun i n => μ (E i n)) Finset.univ fun i _ => loss_tendsto tr hk (hu i))
  filter_upwards [(tendsto_order.mp hsum).2 (μ K) hp] with n hn
  by_contra! hz
  let A : Set G := {x | x ∈ K ∧ ∀ i, x-u i n ∈ K}
  have hsub : K ⊆ A ∪ ⋃ i, E i n := by
    intro x hx
    by_cases h : ∀ i, x-u i n ∈ K
    · exact Or.inl ⟨hx,h⟩
    · push_neg at h
      obtain ⟨i,hi⟩ := h
      exact Or.inr (mem_iUnion.mpr ⟨i,hx,hi⟩)
  have he := (measure_mono (μ := μ) hsub).trans (measure_union_le _ _)
  rw [show μ A = 0 from le_antisymm hz (zero_le _),zero_add] at he
  exact hn.not_ge (he.trans (measure_iUnion_fintype_le _ _))

theorem finite_test (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ)
    [Fintype ι] [l.NeBot] {S : Set G} (hs : NullMeasurableSet S μ) (hf : μ S ≠ ⊤)
    (u : ι → X → G) (hu : ∀ i, Tendsto (u i) l (𝓝 0))
    (he : ∀ᶠ n in l, ∀ᵐ x ∂μ, x ∈ S → ¬ ∀ i, x-u i n ∈ S) : μ S = 0 := by
  by_contra hn
  obtain ⟨A,hA,hm,ha⟩ := hs.exists_measurable_subset_ae_eq
  obtain ⟨K,hK,hk,hp⟩ := hm.exists_lt_isCompact_of_ne_top
    (show μ A ≠ ⊤ by rw [measure_congr ha]; exact hf)
    (show 0 < μ A by rw [measure_congr ha]; exact pos_iff_ne_zero.mpr hn)
  obtain ⟨n,hpos,hbad⟩ := ((compact_test tr hk hp u hu).and he).exists
  apply hpos.ne'
  apply measure_mono_null _ (ae_iff.mp hbad)
  intro x hx h
  exact h (hA (hK hx.1)) (fun i => hA (hK (hx.2 i)))

end PlanarTiling
