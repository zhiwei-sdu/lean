import PlanarTiling.TestError

/-! The compact-window order bound gives a uniform quadratic remainder
after pairing with the distribution. -/
noncomputable section
namespace PlanarTiling.Distribution
open Set Function Metric Filter Topology
open scoped ContDiff Pointwise
variable {U K H : Region} {v w : Plane} {f g : Plane → ℂ}
variable {T : Dual U} {m : ℕ} {B C : ℝ}
variable {δ : ℝ}

theorem test_buffer (ho : IsOpen U) (hf : f ∈ tests U) :
    ∃ K, IsCompact K ∧ On K f ∧ ∃ δ : ℝ, 0 < δ ∧ cthickening δ K ⊆ U := by
  obtain ⟨K,hk,hu,hf⟩ := hf
  exact ⟨K,hk,hf,hk.exists_cthickening_subset_open ho hu⟩

theorem test_move (ho : IsOpen U) (hf : f ∈ tests U) :
    ∀ᶠ v in 𝓝 (0:Plane), trans v f ∈ tests U := by
  obtain ⟨K,hk,h,δ,hd,hu⟩ := test_buffer ho hf
  filter_upwards [ball_mem_nhds (0:Plane) hd] with v hv
  rw [mem_ball,dist_zero_right] at hv
  exact ⟨_,hk.cthickening,hu,h.translated hv.le⟩

theorem pair_error_bound (hr : Regular T) (hk : IsCompact K) (hf : On K f)
    (hu : cthickening δ K ⊆ U) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ w v : Plane, ‖w‖ ≤ δ → ‖w+v‖ ≤ δ →
      ‖pair T (trans (w+v) f) - pair T (trans w f) - pair T (trans w (partialD v f))‖ ≤
        A * ‖v‖^2 := by
  obtain ⟨m,C,hC,h⟩ := hr _ hk.cthickening hu
  obtain ⟨B,hB,hj⟩ := error_jet hk hf m
  refine ⟨C*B,mul_nonneg hC hB,fun w v hw hv => ?_⟩
  have h₁ := hf.translated hv
  have h₂ := hf.translated hw
  have h₃ := (hf.deriv hk v).translated hw
  have hi : ∀ g, On (cthickening δ K) g → g ∈ tests U :=
    fun g hg => ⟨_,hk.cthickening,hu,hg⟩
  rw [← pair_sub _ (hi _ h₁) (hi _ h₂),← pair_sub _ (hi _ (h₁.sub h₂)) (hi _ h₃),
    mul_assoc]
  exact h _ ((h₁.sub h₂).sub h₃) _ (by positivity) (hj w v)

theorem pair_expansion (ho : IsOpen U) (hr : Regular T) (hf : f ∈ tests U) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ v in 𝓝 (0:Plane),
      ‖pair T (trans v f) - pair T f - pair T (partialD v f)‖ ≤ A * ‖v‖^2 := by
  obtain ⟨K,hk,h,δ,hd,hu⟩ := test_buffer ho hf
  obtain ⟨A,hA,he⟩ := pair_error_bound hr hk h hu
  refine ⟨A,hA,?_⟩
  filter_upwards [ball_mem_nhds (0:Plane) hd] with v hv
  rw [mem_ball,dist_zero_right] at hv
  simpa only [zero_add,trans_zero] using he 0 v (by simpa using hd.le)
    (by simpa using hv.le)

theorem pair_dir_continuous (T : Dual U) (hf : f ∈ tests U) :
    Continuous (fun v => pair T (partialD v f)) := by
  rw [funext (pair_direction T hf)]
  exact (Complex.continuous_ofReal.comp continuous_fst).mul continuous_const |>.add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)

theorem pair_continuous (ho : IsOpen U) (hr : Regular T) (hf : f ∈ tests U) :
    ContinuousAt (fun v => pair T (trans v f)) 0 := by
  obtain ⟨A,_,ha⟩ := pair_expansion ho hr hf
  have ht : Tendsto (fun v : Plane => A * ‖v‖^2) (𝓝 0) (𝓝 0) := by
    have hi : Tendsto (fun x : Plane => x) (𝓝 0) (𝓝 0) := tendsto_id
    simpa using (hi.norm.pow 2).const_mul A
  have he := squeeze_zero_norm' ha ht
  have hd := (pair_dir_continuous T hf).tendsto 0
  have hd0 : pair T (partialD 0 f) = 0 := by rw [pair_direction T hf]; simp
  have H := (he.add hd).add (tendsto_const_nhds (x := pair T f))
  simpa only [ContinuousAt,sub_add_cancel,hd0,zero_add,trans_zero] using H

end PlanarTiling.Distribution
