import PlanarTiling.MeasurableLoss

/-! Under any family of small translations, the measure of points
where a fixed finite labelling changes goes to zero on each bounded
test set. The common bad set for finitely many tests also shrinks. -/
noncomputable section
namespace PlanarTiling
open Set MeasureTheory Filter Topology
variable {G X : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {l : Filter X} {Q : Set G}

theorem label_loss (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ)
    (hq : MeasurableSet Q) (hf : μ Q ≠ ⊤)
    {f : G → ℤ} (hm : Measurable f) (hb : (range f).Finite)
    {v : X → G} (hv : Tendsto v l (𝓝 0)) :
    Tendsto (fun n => μ {x ∈ Q | f (x+v n) ≠ f x}) l (𝓝 0) := by
  classical
  let A := fun k => Q ∩ {x | f x = k}
  have ha (k) : MeasurableSet (A k) := hq.inter (hm (measurableSet_singleton _))
  have hfin (k) : μ (A k) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hf)).ne
  let E := fun (k : ℤ) (n : X) => A k \ ((fun x => x+v n) ⁻¹' A k)
  have he (k) : Tendsto (fun n => μ (E k n)) l (𝓝 0) := by
    have hh : Tendsto (fun n => -v n) l (𝓝 0) := by simpa only [neg_zero] using hv.neg
    simpa only [E,sub_neg_eq_add] using measurable_loss tr (ha k) (hfin k) hh
  have hh : Tendsto (fun n => ∑ k ∈ hb.toFinset, μ (E k n)) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum (a := fun _ => (0 : ENNReal)) (f := fun k n => μ (E k n))
        hb.toFinset (fun k _ => he k)
  refine tendsto_order.mpr ⟨fun r hr => (not_lt_of_ge (zero_le r) hr).elim,?_⟩
  intro e he'
  filter_upwards [(tendsto_order.mp hh).2 _ he'] with n hn
  apply lt_of_le_of_lt _ hn
  refine (measure_mono ?_).trans (measure_biUnion_finset_le hb.toFinset (fun k => E k n))
  rintro x ⟨hx,hy⟩
  exact mem_iUnion₂.mpr ⟨f x,hb.mem_toFinset.mpr (mem_range_self x),⟨hx,rfl⟩,fun hz => hy hz.2⟩

theorem simultaneous_loss {I : Type*} {s : Finset I}
    (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ)
    (hq : MeasurableSet Q) (hf : μ Q ≠ ⊤)
    {F : I → G → ℤ} (hm : ∀ i ∈ s, Measurable (F i)) (hb : ∀ i ∈ s, (range (F i)).Finite)
    {v : I → X → G} (hv : ∀ i ∈ s, Tendsto (v i) l (𝓝 0)) :
    Tendsto (fun n => μ {x ∈ Q | ∃ i ∈ s, F i (x+v i n) ≠ F i x}) l (𝓝 0) := by
  let E := fun i n => {x ∈ Q | F i (x+v i n) ≠ F i x}
  have hh : Tendsto (fun n => ∑ i ∈ s, μ (E i n)) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum (a := fun _ => (0 : ENNReal)) (f := fun i n => μ (E i n))
        s (fun i hi => label_loss tr hq hf (hm i hi) (hb i hi) (hv i hi))
  refine tendsto_order.mpr ⟨fun r hr => (not_lt_of_ge (zero_le r) hr).elim,?_⟩
  intro e he
  filter_upwards [(tendsto_order.mp hh).2 _ he] with n hn
  apply lt_of_le_of_lt _ hn
  refine (measure_mono ?_).trans (measure_biUnion_finset_le s (fun i => E i n))
  rintro x ⟨hx,i,hi,hy⟩
  exact mem_iUnion₂.mpr ⟨i,hi,hx,hy⟩

end PlanarTiling
