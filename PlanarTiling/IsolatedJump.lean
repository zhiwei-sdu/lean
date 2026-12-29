import PlanarTiling.DominantRay

/-! If variations do not accumulate at zero, the two sides have
constant values. Their sum is invariant under central reflection. -/
noncomputable section
namespace PlanarTiling.Ray
open Set Function Filter Metric Topology MeasureTheory Shift

theorem neg_preserves : MeasurePreserving (fun x : ℝ => -x) volume volume := by
  refine ⟨measurable_id.neg,?_⟩
  ext S hS
  rw [Measure.map_apply (show Measurable (fun x : ℝ => -x) from measurable_id.neg) hS]
  simpa using Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0) S

theorem reflection_sum {g : ℝ → ℤ} (h : ¬Accumulates g) :
    ∃ c, NearAE volume 0 (fun t => g t + g (-t) = c) := by
  have hh : ∀ᶠ t in 𝓝[≠] (0:ℝ), ConstantNear volume t g :=
    (not_frequently.mp h).mono fun _ he => not_not.mp he
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hh)
  have hp : ConstantOn volume (Ioo 0 r) g := by
    apply constant_glue isPreconnected_Ioo
    rintro x ⟨hx,hy⟩
    exact he (by rw [Real.dist_0_eq_abs,abs_of_pos hx]; exact hy) (ne_of_gt hx)
  have hn : ConstantOn volume (Ioo (-r) 0) g := by
    apply constant_glue isPreconnected_Ioo
    rintro x ⟨hx,hy⟩
    exact he (by rw [Real.dist_0_eq_abs,abs_of_neg hy]; linarith) hy.ne
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hn
  have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)
  refine ⟨a+b,r,hr,?_⟩
  filter_upwards [ha,hb,neg_preserves.quasiMeasurePreserving.ae
    (ha.and hb),h0] with x hx hy hz hx' he'
  rw [mem_ball,Real.dist_0_eq_abs,abs_lt] at he'
  rcases lt_or_gt_of_ne hx' with h|h
  · rw [hy ⟨he'.1,h⟩,hz.1 ⟨by linarith,by linarith⟩,add_comm]
  · rw [hx ⟨h,he'.2⟩,hz.2 ⟨by linarith,by linarith⟩]

def mirror (p x : Plane) : Plane := p - (x-p)

theorem mirror_lim (p : Plane) :
    Tendsto (mirror p) (𝓝 p ⊓ ae volume) (𝓝 p ⊓ ae volume) := by
  have ht : Tendsto (mirror p) (𝓝 p) (𝓝 p) := by
    have hc : Continuous (mirror p) := continuous_const.sub (continuous_id.sub continuous_const)
    simpa only [mirror,sub_self,sub_zero] using hc.tendsto p
  have hn : MeasurePreserving (fun x : Plane => -x) volume volume :=
    neg_preserves.prod neg_preserves
  have he : mirror p = (fun x : Plane => -x) ∘ (fun x : Plane => x-(p+p)) := by
    funext x
    simp only [mirror,comp_apply]
    abel
  apply ht.inf
  rw [he]
  exact (hn.comp (plane_translate _)).quasiMeasurePreserving.tendsto_ae

theorem mirror_det (p d x : Plane) : det d (mirror p x - p) = -det d (x-p) := by
  have he : mirror p x - p = -(x-p) := by unfold mirror; abel
  rw [he]
  simp only [det,Prod.fst_neg,Prod.snd_neg]
  ring

end PlanarTiling.Ray
