import PlanarTiling.Stability

/-! Closedness of local laws for finite lists of translates. -/
noncomputable section
namespace PlanarTiling
open Set MeasureTheory Metric Filter Topology

variable {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {X ι : Type*} {l : Filter X}

def pattern (Ω : ι → Set G) (a : ι → G) (x : G) : Set ι := {i | x-a i ∈ Ω i}

omit [BorelSpace G] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
theorem pattern_meas [Countable ι]
    (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ)
    {Ω : ι → Set G} (hm : ∀ i, NullMeasurableSet (Ω i) μ)
    (a : ι → G) (q : Set ι) : NullMeasurableSet {x | pattern Ω a x = q} μ := by
  classical
  let H := fun i => (fun x : G => x-a i) ⁻¹' Ω i
  have eh : {x | pattern Ω a x = q} = ⋂ i, if i ∈ q then H i else (H i)ᶜ := by
    ext x
    simp only [mem_setOf_eq,mem_iInter,Set.ext_iff,pattern]
    apply forall_congr'
    intro i
    by_cases hi : i ∈ q <;> simp [hi,H]
  rw [eh]
  apply NullMeasurableSet.iInter
  intro i
  have h : NullMeasurableSet (H i) μ := (hm i).preimage (tr _).quasiMeasurePreserving
  split
  · exact h
  · exact h.compl

theorem finite_law [Finite ι] [l.NeBot]
    (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ)
    {Ω : ι → Set G} (hm : ∀ i, NullMeasurableSet (Ω i) μ)
    {W : Set G} (hw : NullMeasurableSet W μ) (hf : μ W ≠ ⊤)
    {a : ι → G} {b : X → ι → G} (hb : ∀ i, Tendsto (fun n => b n i) l (𝓝 (a i)))
    (P : Set ι → Prop) (he : ∀ᶠ n in l, ∀ᵐ x ∂μ, x ∈ W → P (pattern Ω (b n) x)) :
    ∀ᵐ x ∂μ, x ∈ W → P (pattern Ω a x) := by
  classical
  letI := Fintype.ofFinite ι
  have h : ∀ᵐ x ∂μ, ∀ q : Set ι, x ∈ W → pattern Ω a x = q → P q := by
    rw [ae_all_iff]
    intro q
    by_cases hp : P q
    · exact Eventually.of_forall fun _ _ _ => hp
    let S := W ∩ {x | pattern Ω a x = q}
    have hs := hw.inter (pattern_meas tr hm a q)
    have hfin : μ S ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hf)).ne
    let u := fun (i : ι) (n : X) => b n i - a i
    have hzero (i : ι) : Tendsto (u i) l (𝓝 0) := by simpa [u] using (hb i).sub_const (a i)
    have hz : μ S = 0 := by
      apply finite_test tr hs hfin u hzero
      filter_upwards [he] with n hn
      filter_upwards [hn] with x hx
      intro hS hu
      have eq : pattern Ω (b n) x = q := by
        ext i
        have e : pattern Ω a (x-u i n) = q := (hu i).2
        rw [← e]
        change x - b n i ∈ Ω i ↔ x - u i n - a i ∈ Ω i
        rw [show x - u i n - a i = x - b n i by unfold u; abel]
      exact hp (eq ▸ hx hS.1)
    apply ae_iff.mpr
    apply measure_mono_null _ hz
    intro x hx
    by_contra hnot
    exact hx (fun hw' heq => (hnot ⟨hw',heq⟩).elim)
  filter_upwards [h] with x hx hw'
  exact hx _ hw' rfl

theorem local_to_global {P : Plane → Prop}
    (h : ∀ n : ℕ, ∀ᵐ x ∂volume, x ∈ ball (0:Plane) (n:ℝ) → P x) :
    ∀ᵐ x ∂volume, P x := by
  filter_upwards [ae_all_iff.mpr h] with x hx
  obtain ⟨n,hn⟩ := exists_nat_gt (dist x 0)
  exact hx n hn

end PlanarTiling
