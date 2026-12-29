import PlanarTiling.Stability

/-! For a measurable set of finite measure, the loss under a small
translation tends to zero. This form is also used in parameter space. -/
noncomputable section
namespace PlanarTiling
open Set MeasureTheory Metric Filter Topology
variable {G X : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {l : Filter X}

theorem measurable_loss (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ)
    {S : Set G} (hs : MeasurableSet S) (hf : μ S ≠ ⊤)
    {v : X → G} (hv : Tendsto v l (𝓝 0)) :
    Tendsto (fun n => μ (S \ ((fun x => x-v n) ⁻¹' S))) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun r hr => (not_lt_of_ge (zero_le r) hr).elim,?_⟩
  intro e he
  by_cases hz : μ S = 0
  · exact Eventually.of_forall fun _ =>
      lt_of_le_of_lt (measure_mono diff_subset) (hz.symm ▸ he)
  by_cases ht : e = ⊤
  · subst e
    exact Eventually.of_forall fun _ => lt_of_le_of_lt (measure_mono diff_subset)
      (lt_top_iff_ne_top.mpr hf)
  have he' : 0 < e/2 := ENNReal.half_pos he.ne'
  have het : e/2 ≠ ⊤ := ((ENNReal.half_lt_self he.ne' ht).trans_le le_top).ne
  obtain ⟨K,hKS,hK,hp⟩ := hs.exists_lt_isCompact_of_ne_top hf (ENNReal.sub_lt_self hf hz he'.ne')
  have hk : μ (S \ K) < e/2 := by
    apply measure_diff_lt_of_lt_add hK.measurableSet.nullMeasurableSet hKS hK.measure_lt_top.ne
    exact lt_of_le_of_lt le_tsub_add (ENNReal.add_lt_add_of_lt_of_le het hp le_rfl)
  filter_upwards [(tendsto_order.mp (loss_tendsto tr hK hv)).2 _ he'] with n hn
  have hsub : S \ ((fun x => x-v n) ⁻¹' S) ⊆ (S \ K) ∪ (K \ ((fun x => x-v n) ⁻¹' K)) := by
    rintro x ⟨hx,hy⟩
    by_cases h : x ∈ K
    · exact Or.inr ⟨h,fun e => hy (hKS e)⟩
    · exact Or.inl ⟨hx,h⟩
  refine lt_of_le_of_lt ((measure_mono hsub).trans (measure_union_le _ _)) ?_
  exact lt_of_lt_of_eq (ENNReal.add_lt_add_of_lt_of_le hn.ne_top hk hn.le)
    (ENNReal.add_halves e)

end PlanarTiling
