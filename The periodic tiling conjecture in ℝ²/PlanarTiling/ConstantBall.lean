import PlanarTiling.SimpleRays

/-! Change the order of the translation and base-point quantifiers
before choosing a slice on which every allowed endpoint is compared. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Metric Filter MeasureTheory Topology

variable {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G]
    {μ : Measure G} {S : Set G} {p : G} {r : ℝ} {f : G → ℤ}

def ConstantOn (μ : Measure G) (S : Set G) (f : G → ℤ) : Prop :=
  ∃ c : ℤ, ∀ᵐ x ∂μ, x ∈ S → f x = c

def ConstantNear (μ : Measure G) (p : G) (f : G → ℤ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ConstantOn μ (ball p r) f

omit [NormedAddCommGroup G] in
theorem ConstantOn.mono {T : Set G} (h : ConstantOn μ S f) (ht : T ⊆ S) :
    ConstantOn μ T f := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  filter_upwards [hc] with x hx ht'
  exact hx (ht ht')

variable [BorelSpace G] [SecondCountableTopology G] [SFinite μ]

theorem constant_of_invariance
    (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ) (hm : Measurable f)
    (hs : MeasurableSet S) (hp : 0 < μ S)
    (hi : ∀ v, ∀ᵐ x ∂μ, x ∈ S → x+v ∈ S → f x = f (x+v)) :
    ConstantOn μ S f := by
  let P := fun (v x : G) => x ∈ S → x+v ∈ S → f x = f (x+v)
  have hP : MeasurableSet {z : G × G | P z.1 z.2} := by
    simp only [P,imp_iff_not_or]
    exact (hs.preimage measurable_snd).compl.union
      ((hs.preimage (measurable_snd.add measurable_fst)).compl.union
        (measurableSet_eq_fun (hm.comp measurable_snd)
          (hm.comp (measurable_snd.add measurable_fst))))
  have h : ∀ᵐ x ∂μ, ∀ᵐ v ∂μ, P v x :=
    (Measure.ae_ae_comm hP).mp (Eventually.of_forall hi)
  obtain ⟨x,hx,hk⟩ := ((frequently_ae_iff.mpr hp.ne').and_eventually h).exists
  refine ⟨f x,?_⟩
  filter_upwards [(tr x).quasiMeasurePreserving.ae hk] with y hy hys
  unfold P at hy
  rw [add_sub_cancel] at hy
  exact (hy hx hys).symm

variable [μ.IsOpenPosMeasure]

theorem constant_ball (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ)
    (hm : Measurable f) (hr : 0 < r)
    (hi : ∀ v, ‖v‖ < r → ZeroBall μ p r (act (delta v) f)) :
    ConstantOn μ (ball p (r/2)) f := by
  apply constant_of_invariance tr hm isOpen_ball.measurableSet (measure_ball_pos _ _ (by positivity))
  intro v
  by_cases hv : ‖v‖ < r
  · filter_upwards [hi v hv] with x hx hy _
    have he := hx (ball_subset_ball (show r/2 ≤ r by linarith) hy)
    rwa [delta_apply,sub_eq_zero] at he
  · apply Eventually.of_forall
    intro x hx hy
    have h : dist (x+v) x < r := by
      rw [mem_ball] at hx hy
      linarith [dist_triangle (x+v) p x,dist_comm p x]
    exact (hv (by simpa [dist_eq_norm] using h)).elim

end PlanarTiling.Shift
