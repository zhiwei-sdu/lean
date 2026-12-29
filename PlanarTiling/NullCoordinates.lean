import PlanarTiling.ChartSlices

/-! Changes in null sets do not affect the local transverse
profiles. Both scaling on the line and the determinant coordinate
preserve negligibility of exceptional sets under preimages. -/
noncomputable section
namespace PlanarTiling.Ray
open Set MeasureTheory Filter Function Metric Topology Shift

theorem scale_near {f : ℝ → ℤ} {a : ℝ} (ha : a ≠ 0)
    (h : ConstantNear volume 0 (fun y => f (a*y))) : ConstantNear volume 0 f := by
  obtain ⟨c,hc⟩ := constantNear_iff.mp h
  have hn : Tendsto (fun t : ℝ => a⁻¹*t) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa only [id_eq,mul_zero] using (tendsto_id (x := 𝓝 (0:ℝ))).const_mul a⁻¹
  have he : Tendsto (fun t : ℝ => a⁻¹*t) (ae volume) (ae volume) := by
    apply tendsto_def.mpr
    intro S hS
    rw [mem_ae_iff] at hS ⊢
    rw [← preimage_compl,Real.volume_preimage_mul_left (inv_ne_zero ha),hS,mul_zero]
  apply constantNear_iff.mpr
  refine ⟨c,?_⟩
  filter_upwards [(hn.inf he).eventually hc] with t ht
  simpa only [mul_inv_cancel_left₀ ha] using ht

theorem transverse_nulls {d : Plane} (hd : d ≠ 0) (p : Plane) :
    Measure.QuasiMeasurePreserving (fun x => det d (x-p)) volume volume := by
  have h : det d (dual d) ≠ 0 := (dual_spec hd).symm ▸ one_ne_zero
  let e := (coordinatesOf h).symm
  have hv : Measure.QuasiMeasurePreserving Prod.snd (volume : Measure Plane) volume :=
    Measure.quasiMeasurePreserving_snd
  have ht := hv.comp ((Change.nulls e).comp (plane_translate p).quasiMeasurePreserving)
  have eq : (fun x => det d (x-p)) = Prod.snd ∘ e ∘ (fun x : Plane => x-p) := by
    funext x
    change det d (x-p) = (coords d (dual d) (x-p)).2
    simp only [coords,dual_spec hd,div_one]
  rw [eq]
  exact ht

theorem transverse_near {d : Plane} (hd : d ≠ 0) (p : Plane) :
    Tendsto (fun x => det d (x-p)) (𝓝 p ⊓ ae volume) (𝓝 0 ⊓ ae volume) := by
  have he : Tendsto (fun x => det d (x-p)) (𝓝 p) (𝓝 0) := by
    have h := ((continuous_det d).comp (continuous_id.sub (continuous_const (y := p)))).tendsto p
    simpa only [comp_apply,id_eq,sub_self,show det d 0 = 0 by simp [det]] using h
  exact he.inf (transverse_nulls hd p).tendsto_ae

end PlanarTiling.Ray
