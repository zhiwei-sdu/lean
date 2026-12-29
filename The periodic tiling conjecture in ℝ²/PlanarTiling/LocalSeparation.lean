import PlanarTiling.ClosedProduct
import PlanarTiling.LimitRay

/-! Local separation for bounded integer colours, in place of the
distribution lemma used in the first part of the appendix. This
statement also works on the line, with distinct real shifts. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Filter Function Topology Equiv Metric MeasureTheory
variable {G I X : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [NormedSpace ℝ G]

def MixedZero (μ : Measure G) (p : G) (r : ℝ) (s : Finset I) (u : I → G) (f : G → ℤ) : Prop :=
  ∀ a : I → ℝ, (∑ i ∈ s, ‖a i • u i‖) < r →
    ZeroBall μ p r (act (differences s (fun i => a i • u i)) f)

variable [BorelSpace G] [ProperSpace G] {μ : Measure G}
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] {l : Filter X} [l.NeBot]
    {p : G} {r R : ℝ}

theorem rays_zero (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ)
    {f : G → ℤ} (hm : Measurable f) (hr : r+r ≤ R) {s : Finset I} {u : I → G}
    {d : X → I → G} (hd : ∀ n i, d n i ≠ 0)
    (hl : ∀ i, Tendsto (fun n => d n i) l (𝓝 0))
    (hu : ∀ i, Tendsto (fun n => unitStep (d n i)) l (𝓝 (u i)))
    (hz : ∀ᶠ n in l, ZeroBall μ p R (act (differences s (d n)) f)) :
    MixedZero μ p r s u f := by
  intro a ha
  let m := fun n i => ⌊a i/‖d n i‖⌋
  have he (i) : Tendsto (fun n => m n i • d n i) l (𝓝 (a i • u i)) :=
    round_limit (fun n => hd n i) (hl i) (hu i) _
  have ht : Tendsto (fun n => ∑ i ∈ s, ‖m n i • d n i‖) l (𝓝 (∑ i ∈ s, ‖a i • u i‖)) :=
    tendsto_finset_sum s (fun i _ => (he i).norm)
  apply closed_product tr hm (b := fun n i => m n i • d n i) (fun i _ => he i)
  filter_upwards [hz,ht.eventually (gt_mem_nhds ha)] with n hn hn'
  exact hn.telescope tr (m n) ((add_le_add_left hn'.le _).trans hr)

variable [Fintype I] [DecidableEq I] [Nontrivial G] [IsAddTorsionFree G]
    {h : X → I → G} {F : I → G → ℤ} {B : ℕ}

theorem separate_local (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ)
    (hr : r+r < R) (hm : ∀ i, Measurable (F i)) (hb : ∀ i x, (F i x).natAbs ≤ B)
    (hlim : ∀ i, Tendsto (fun n => h n i) l (𝓝 0))
    (hi : ∀ᶠ n in l, Injective (h n)) (c : X → ℤ)
    (hs : ∀ᶠ n in l, ∀ᵐ x ∂μ, x ∈ ball p R → ∑ i, F i (x+h n i) = c n) :
    ∃ u : Perm I → G, (∀ σ, ‖u σ‖ = 1) ∧
      ∀ i, MixedZero μ p r Finset.univ u (F i) := by
  obtain ⟨d,hd,hl,hz⟩ := small_product tr hr hb hlim hi c hs
  choose u hu ht using fun σ => unitLimit (fun n => d n σ) (fun n => hd n σ)
  refine ⟨u,hu,fun i => ?_⟩
  exact rays_zero tr (hm i) le_rfl hd (fun σ => (hl σ).mono_left tailU_le) ht
    ((hz i).filter_mono tailU_le)

end PlanarTiling.Shift
