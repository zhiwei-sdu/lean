import PlanarTiling.Patterns

/-! Stability of any test on finitely many translates of an
integer-valued observable. No measurability of the test is required. -/
noncomputable section
namespace PlanarTiling
open Set Filter MeasureTheory Topology Metric
variable {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {X ι : Type*} {l : Filter X}

theorem integer_law [Finite ι] [l.NeBot]
    (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ)
    {f : G → ℤ} (hm : Measurable f) {W : Set G} (hw : MeasurableSet W) (hf : μ W ≠ ⊤)
    {a : ι → G} {b : X → ι → G} (hb : ∀ i, Tendsto (fun n => b n i) l (𝓝 (a i)))
    (P : (ι → ℤ) → Prop)
    (he : ∀ᶠ n in l, ∀ᵐ x ∂μ, x ∈ W → P (fun i => f (x+b n i))) :
    ∀ᵐ x ∂μ, x ∈ W → P (fun i => f (x+a i)) := by
  classical
  letI := Fintype.ofFinite ι
  have h : ∀ᵐ x ∂μ, ∀ q : ι → ℤ, x ∈ W → (∀ i, f (x+a i) = q i) → P q := by
    rw [ae_all_iff]
    intro q
    by_cases hp : P q
    · exact Eventually.of_forall fun _ _ _ => hp
    let S := W ∩ ⋂ i, {x | f (x+a i) = q i}
    have hs : MeasurableSet S := hw.inter (MeasurableSet.iInter fun i =>
      (hm.comp (measurable_id.add_const _)) (measurableSet_singleton _))
    have hfin : μ S ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hf)).ne
    let u := fun (i : ι) (n : X) => a i - b n i
    have hzero (i : ι) : Tendsto (u i) l (𝓝 0) := by
      simpa [u] using (tendsto_const_nhds (x := a i)).sub (hb i)
    have hz : μ S = 0 := by
      apply finite_test tr hs.nullMeasurableSet hfin u hzero
      filter_upwards [he] with n hn
      filter_upwards [hn] with x hx hS hu
      have eq : (fun i => f (x+b n i)) = q := by
        funext i
        have e : f (x - u i n + a i) = q i := mem_iInter.mp (hu i).2 i
        rwa [show x - u i n + a i = x + b n i by unfold u; abel] at e
      exact hp (eq ▸ hx hS.1)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx hw' hq
    exact (hx ⟨hw',mem_iInter.mpr hq⟩).elim
  filter_upwards [h] with x hx hw'
  exact hx _ hw' fun _ => rfl

end PlanarTiling
