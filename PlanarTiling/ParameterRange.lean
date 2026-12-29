import PlanarTiling.TypicalBase
import PlanarTiling.MixedLoss

/-! A common parameter interval works on a whole smaller ball.
Almost every base point is good for almost every parameter, and
the exceptional mixed vertices occupy less than half a test box. -/
noncomputable section
namespace PlanarTiling.Ray
open Set Filter Function MeasureTheory Metric Topology Shift
variable {I : Type*} [Fintype I] {s : Finset I} {u : I → Plane} {a R : ℝ}

omit [Fintype I] in
theorem low_cost (hu : ∀ i, ‖u i‖ = 1) (ha : 0 < a) (hs : s.card * (a+a) < R)
    {z b : I → ℝ} (hz : z ∈ box I a) (hb : ∀ i, |b i| < a) :
    cost s u (z-b) < R := by
  have he (i) : ‖steps u (z-b) i‖ ≤ a+a := by
    simp only [steps,Pi.sub_apply,norm_smul,hu,mul_one,Real.norm_eq_abs]
    have h := box_mem.mp hz i
    rw [mem_Ico] at h
    have h₁ := abs_lt.mp (hb i)
    apply abs_le.mpr
    constructor <;> linarith
  apply lt_of_le_of_lt _ hs
  exact (Finset.sum_le_sum (fun i _ => he i)).trans
    (by rw [Finset.sum_const,nsmul_eq_mul])

def Good (p : Plane) (s : Finset I) (u : I → Plane) (f : Config) (a : ℝ) (x : Plane) : Prop :=
  volume (bad p s u f a x) < floorMass I a / 2 ∧
  ∀ᵐ z ∂volume, z ∈ box I a → test s u f (z-component u p x) x = 0

theorem good_bases {p : Plane} {f : Config} (hr : 0 < R)
    (hs : SimpleRays s u) (hu : ∀ i, ‖u i‖ = 1)
    (hm : Measurable f) (hb : (range f).Finite) (h : MixedZero volume p R s u f) :
    ∃ a r : ℝ, 0 < a ∧ 0 < r ∧ ∀ᵐ x ∂volume, x ∈ ball p r → Good p s u f a x := by
  let a := R / (2*((s.card:ℝ)+1))
  have ha : 0 < a := by unfold a; positivity
  have hs' : (s.card:ℝ)*(a+a) < R := by
    have he : a*(2*((s.card:ℝ)+1)) = R := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hc : ∀ᶠ x in 𝓝 p, ∀ i, |component u p x i| < a := by
    apply eventually_all.mpr
    intro i
    have ht : Tendsto (fun x => |component u p x i|) (𝓝 p) (𝓝 0) := by
      simpa only [comp_apply,component_self,Pi.zero_apply,abs_zero] using
        (((continuous_apply i).comp (component_cont u p)).abs.tendsto p)
    exact ht.eventually (gt_mem_nhds ha)
  have ht := (tendsto_order.mp (mixed_loss hs hu hm hb p a)).2 _
    (ENNReal.half_pos (floorMass_pos (I := I) ha).ne')
  obtain ⟨r,hp,hx⟩ := Metric.eventually_nhds_iff.mp (ht.and hc)
  refine ⟨a,min R r,ha,lt_min hr hp,?_⟩
  filter_upwards [typical hm h] with x he hx'
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (mem_ball.mp hx')
  exact ⟨(hx h₂).1,he.mono fun z hz hz' => hz h₁ (low_cost hu ha hs' hz' (hx h₂).2)⟩

end PlanarTiling.Ray
