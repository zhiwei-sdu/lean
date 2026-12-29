import PlanarTiling.LabelLoss

/-! Passing a local constraint on a finite list of integer labels
to the limit does not require the constraint itself to be measurable. -/
noncomputable section
namespace PlanarTiling
open Set Filter MeasureTheory Topology
variable {G X I : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {l : Filter X} [l.NeBot] [Fintype I]

theorem label_limit (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ)
    {Q : Set G} (hq : MeasurableSet Q) (hf : μ Q ≠ ⊤)
    {F : I → G → ℤ} (hm : ∀ i, Measurable (F i)) (hb : ∀ i, (range (F i)).Finite)
    {v : I → X → G} (hv : ∀ i, Tendsto (v i) l (𝓝 0))
    (P : G → (I → ℤ) → Prop)
    (h : ∀ᶠ n in l, ∀ᵐ x ∂μ, x ∈ Q → P x (fun i => F i (x + v i n))) :
    ∀ᵐ x ∂μ, x ∈ Q → P x (fun i => F i x) := by
  let E := fun n => {x ∈ Q | ∃ i ∈ Finset.univ, F i (x+v i n) ≠ F i x}
  have he : Tendsto (fun n => μ (E n)) l (𝓝 0) :=
    simultaneous_loss tr hq hf (fun i _ => hm i) (fun i _ => hb i) (fun i _ => hv i)
  rw [ae_iff]
  by_contra hn
  obtain ⟨n,ha,hb'⟩ := (h.and ((tendsto_order.mp he).2 _ (pos_iff_ne_zero.mpr hn))).exists
  apply hb'.not_ge
  apply measure_mono_ae
  filter_upwards [ha] with x hx hy
  change ¬(x ∈ Q → P x (fun i => F i x)) at hy
  push_neg at hy
  refine ⟨hy.1,?_⟩
  by_contra! hz
  apply hy.2
  have eq : (fun i => F i (x+v i n)) = (fun i => F i x) :=
    funext fun i => hz i (Finset.mem_univ _)
  exact eq ▸ hx hy.1

end PlanarTiling
