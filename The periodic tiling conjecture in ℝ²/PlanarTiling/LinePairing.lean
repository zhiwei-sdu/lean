import PlanarTiling.DualDirection

/-! Differentiate the pairing along a line inside a common compact
window. The existence of this derivative follows from the order bound. -/
noncomputable section
namespace PlanarTiling.Distribution
open Set Function Metric Filter Topology
open scoped ContDiff Pointwise
variable {U K H : Region} {v w : Plane} {f g : Plane → ℂ}
variable {T : Dual U} {m : ℕ} {B C : ℝ}
open Asymptotics
variable {δ : ℝ} {t : ℝ}

theorem ray_pair_deriv (hr : Regular T) (hk : IsCompact K) (hf : On K f)
    (hu : cthickening δ K ⊆ U) (ht : ‖w+t • v‖ < δ) :
    HasDerivAt (fun s : ℝ => pair T (trans (w+s • v) f))
      (pair (gen U v T) (trans (w+t • v) f)) t := by
  obtain ⟨A,_,ha⟩ := pair_error_bound hr hk hf hu
  let d := w+t • v
  have hi : trans d f ∈ tests U := ⟨_,hk.cthickening,hu,hf.translated ht.le⟩
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  apply IsBigO.trans_isLittleO _ (isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by decide))
  apply isBigO_iff.mpr
  refine ⟨A*‖v‖^2,?_⟩
  have he : ∀ᶠ s : ℝ in 𝓝 0, ‖d+s • v‖ < δ :=
    (show Continuous fun s : ℝ => ‖d+s • v‖ from
      (continuous_const.add (continuous_id.smul continuous_const)).norm).continuousAt.eventually
        (gt_mem_nhds (by simpa only [zero_smul,add_zero] using ht))
  filter_upwards [he] with s hs
  have h := ha d (s • v) ht.le hs.le
  have e : pair T (trans d (partialD (s • v) f)) =
      s • pair (gen U v T) (trans d f) := by
    rw [← partial_trans,← gen_pair _ hi,gen_scale,Complex.real_smul,pair_eq _ hi,pair_eq _ hi]
    rfl
  rw [e,norm_smul,mul_pow,mul_comm (‖s‖^2),← mul_assoc,← norm_pow s] at h
  rw [add_smul,← add_assoc]
  exact h

theorem chain_jet (hr : Regular T) (hk : IsCompact K) (hf : On K f)
    (hu : cthickening δ K ⊆ U) (ht : ‖w+t • v‖ < δ) (n : ℕ) :
    HasDerivAt (fun s : ℝ => pair ((gen U v ^ n) T) (trans (w+s • v) f))
      (pair ((gen U v ^ (n+1)) T) (trans (w+t • v) f)) t := by
  rw [pow_succ']
  exact ray_pair_deriv (hr.power v n) hk hf hu ht

end PlanarTiling.Distribution
