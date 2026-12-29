import PlanarTiling.StraightWindows

/-! Invariance under two transverse families of short translations
forces a single colour vector almost everywhere on a smaller ball. -/
noncomputable section
namespace PlanarTiling.Ray
open Set Filter Metric Function Topology MeasureTheory Shift
variable {K : Type*} {p q d e z : Plane} {F : K → Config}

theorem short_split (hd : det d e ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z in 𝓝 (0:Plane), ∃ u v : Plane, det d u = 0 ∧ det e v = 0 ∧
      ‖u‖ < r ∧ ‖v‖ < r ∧ u+v = z := by
  let J := (coordinatesOf hd).symm
  have hu : Tendsto (fun z => (J z).1 • d) (𝓝 0) (𝓝 0) := by
    simpa using (J.continuous.fst.smul (continuous_const (y := d))).tendsto 0
  have hv : Tendsto (fun z => (J z).2 • e) (𝓝 0) (𝓝 0) := by
    simpa using (J.continuous.snd.smul (continuous_const (y := e))).tendsto 0
  filter_upwards [hu.eventually (ball_mem_nhds _ hr),hv.eventually (ball_mem_nhds _ hr)]
    with z hz hw
  refine ⟨(J z).1 • d,(J z).2 • e,by rw [det_smul,det_self,mul_zero],
    by rw [det_smul,det_self,mul_zero],?_,?_,frame_coords hd z⟩
  · simpa only [mem_ball,dist_zero_right] using hz
  · simpa only [mem_ball,dist_zero_right] using hw

theorem cross_flat [Countable K] (hm : ∀ k, Measurable (F k))
    (h : Straight p d F) (g : Straight p e F) (hde : det d e ≠ 0) : Flat p F := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,g⟩ := g
  obtain ⟨c,hc,hc'⟩ := Metric.mem_nhds_iff.mp (short_split hde (half_pos (lt_min ha hb)))
  let r := min c (min a b/2)
  have hr : 0 < r := lt_min hc (half_pos (lt_min ha hb))
  have he (k) : ConstantOn volume (ball p (r/2)) (F k) := by
    apply constant_ball plane_translate (hm k) hr
    intro z hz
    obtain ⟨u,v,hu,hv,hs,ht,rfl⟩ := hc' (a := z) (by
      rw [mem_ball,dist_zero_right]
      exact hz.trans_le (min_le_left _ _))
    have h₁ : min a b ≤ a := min_le_left _ _
    have h₂ : min a b ≤ b := min_le_right _ _
    filter_upwards [h u hu (by linarith),
      (plane_translate (-u)).quasiMeasurePreserving.ae (g v hv (by linarith))] with x hx hy hx'
    rw [sub_neg_eq_add] at hy
    rw [mem_ball] at hx'
    have h₃ : r ≤ min a b/2 := min_le_right _ _
    have hs' : x+u ∈ ball p b := by
      rw [mem_ball]
      linarith [walk_dist x p u]
    rw [delta_apply,sub_eq_zero,← add_assoc]
    exact (hx (mem_ball.mpr (by linarith)) k).trans (hy hs' k)
  choose C hC using he
  exact ⟨C,r/2,half_pos hr,(ae_all_iff.mpr hC).mono fun _ h t k => h k t⟩

end PlanarTiling.Ray
