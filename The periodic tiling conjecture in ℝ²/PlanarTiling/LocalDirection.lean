import PlanarTiling.TwoColors

/-! A nonzero local period tending to zero gives local invariance
under the full line in a limiting direction. -/
noncomputable section
namespace PlanarTiling.Ray
open Set Function Filter MeasureTheory Metric Topology Shift
variable {K X : Type*} {p d : Plane} {F : K → Config} {R : ℝ}

def Straight (p d : Plane) (F : K → Config) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ z : Plane, det d z = 0 → ‖z‖ < r →
    ∀ᵐ x ∂volume, x ∈ ball p r → ∀ k, F k x = F k (x+z)

theorem AlongRay.straight (h : AlongRay p d F) : Straight p d F := by
  obtain ⟨A,r,hr,he⟩ := h
  refine ⟨r/2,by positivity,?_⟩
  intro z hz hz'
  filter_upwards [he,(plane_translate (-z)).quasiMeasurePreserving.ae he] with x hx hy hx' k
  rw [sub_neg_eq_add] at hy
  have ht : x+z ∈ ball p r := by
    rw [mem_ball] at hx' ⊢
    linarith [walk_dist x p z]
  rw [hx (ball_subset_ball (show r/2 ≤ r by linarith) hx') k,hy ht k,
    add_sub_right_comm,det_add,hz,add_zero]

theorem local_periods [Fintype K] {l : Filter X} [l.NeBot]
    (hr : 0 < R) (hm : ∀ k, Measurable (F k))
    {v : X → Plane} (hn : ∀ n, v n ≠ 0) (hv : Tendsto v l (𝓝 0))
    (h : ∀ᶠ n in l, ∀ᵐ x ∂volume, x ∈ ball p R → ∀ k, F k x = F k (x+v n)) :
    ∃ d : Plane, d ≠ 0 ∧ Straight p d F := by
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le l
  obtain ⟨d,hd,he⟩ := compact_limit (isCompact_sphere (0:Plane) 1)
    u (fun n => unitStep (v n)) (Eventually.of_forall fun n =>
      by simp only [mem_sphere,dist_zero_right,unitStep_norm (hn n)])
  have hd' : d ≠ 0 := by
    intro h0
    simp [h0] at hd
  let g := fun n (_ : Unit) => v n
  have hh (k : K) : ∀ᶠ n in (u : Filter X),
      ZeroBall volume p R (act (differences {()} (g n)) (F k)) := by
    filter_upwards [h.filter_mono hu] with n ht
    filter_upwards [ht] with x hx hx'
    simp only [differences,Finset.prod_singleton,g,delta_apply,sub_eq_zero,hx hx' k]
  refine ⟨d,hd',R/2,by positivity,?_⟩
  intro z hz hz'
  obtain ⟨a,rfl⟩ := parallel hd' hz
  have hz'' (k) : ZeroBall volume p (R/2) (act (delta (a • d)) (F k)) := by
    have hm' := rays_zero plane_translate (hm k) (show R/2+R/2 ≤ R by linarith)
      (u := fun _ => d) (d := g) (fun n _ => hn n) (fun _ => hv.mono_left hu) (fun _ => he) (hh k)
    simpa only [differences,Finset.prod_singleton] using
      hm' (fun _ => a) (by simpa only [Finset.sum_singleton] using hz')
  filter_upwards [ae_all_iff.mpr hz''] with x hx hx' k
  have hk := hx k hx'
  rwa [delta_apply,sub_eq_zero] at hk

end PlanarTiling.Ray
