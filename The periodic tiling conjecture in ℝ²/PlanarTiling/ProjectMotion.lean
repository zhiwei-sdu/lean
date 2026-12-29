import PlanarTiling.ActiveProfile

/-! Project each moving exact-cover identity using a bounded
cylinder in the invariant coordinates. -/
noncomputable section
namespace PlanarTiling.Ray
open Set Filter Metric Function Topology MeasureTheory Shift
variable {K : Type*} {p q d e z : Plane} {F : K → Config}

variable {G : K → ℝ → ℤ} {r R : ℝ} {s : Finset K} {v : K → Plane}

theorem project_motion (hd : d ≠ 0)
    (he : ∀ᵐ x ∂volume, ∀ k, F k x = G k (det d x))
    (hR : ∀ t ∈ ball (0:ℝ) r, ∀ y ∈ ball (0:ℝ) 1, sample 0 d t y ∈ ball 0 R)
    (hs : ∀ᵐ x ∂volume, x ∈ ball (0:Plane) R → ∑ k ∈ s, F k (x+v k) = 1) :
    ∀ᵐ t ∂volume, t ∈ ball (0:ℝ) r → ∑ k : ↥s, G k.val (t+det d (v k.val)) = 1 := by
  have hx : ∀ᵐ x ∂volume, x ∈ ball (0:Plane) R →
      ∑ k : ↥s, G k.val (det d x+det d (v k.val)) = 1 := by
    filter_upwards [hs,ae_all_iff.mpr (fun k : ↥s =>
      (plane_translate (-v k.val)).quasiMeasurePreserving.ae he)] with x ht hu hx
    rw [← ht hx,← Finset.sum_coe_sort s (fun k => F k (x+v k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    simpa only [sub_neg_eq_add,det_add] using (hu k k.val).symm
  have ha := (sample_nulls hd 0).ae hx
  filter_upwards [Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) ha] with t ht ht'
  obtain ⟨y,hy,he'⟩ := ((frequently_ae_iff.mpr
    (measure_ball_pos volume (0:ℝ) one_pos).ne').and_eventually ht).exists
  have eq := sample_transverse hd 0 t y
  rw [sub_zero] at eq
  simpa only [eq] using he' (hR t ht' y hy)

end PlanarTiling.Ray
