import PlanarTiling.PhaseCircle
import PlanarTiling.SmallProduct

/-! Approximate a prescribed real multiple of a limiting direction
by integer multiples of shrinking vectors. Signed lengths are allowed. -/
noncomputable section
namespace PlanarTiling.Shift
open Filter Metric Topology
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

def unitStep (z : G) : G := ‖z‖⁻¹ • z

theorem unitStep_norm {v : G} (h : v ≠ 0) : ‖unitStep v‖ = 1 := by
  rw [unitStep,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀]
  exact norm_ne_zero_iff.mpr h

theorem unitLimit [ProperSpace G] (d : ℕ → G) (hd : ∀ n, d n ≠ 0) :
    ∃ w : G, ‖w‖ = 1 ∧ Tendsto (fun n => unitStep (d n)) (tailU : Filter ℕ) (𝓝 w) := by
  obtain ⟨w,hw,he⟩ := compact_limit (isCompact_sphere (0:G) 1)
    tailU (fun n => unitStep (d n)) (Eventually.of_forall fun n =>
      by simp only [mem_sphere,dist_zero_right,unitStep_norm (hd n)])
  exact ⟨w,by simpa [mem_sphere] using hw,he⟩

variable {X : Type*} {l : Filter X} {d : X → G} {w : G}

theorem round_limit (hd : ∀ n, d n ≠ 0) (hl : Tendsto d l (𝓝 0))
    (hw : Tendsto (fun n => unitStep (d n)) l (𝓝 w)) (a : ℝ) :
    Tendsto (fun n => ⌊a/‖d n‖⌋ • d n) l (𝓝 (a • w)) := by
  let m := fun n => ⌊a/‖d n‖⌋
  have ht : Tendsto (fun n => (m n:ℝ)*‖d n‖) l (𝓝 a) := by
    have hh : Tendsto (fun n => a-‖d n‖) l (𝓝 a) := by
      simpa only [norm_zero,sub_zero] using (tendsto_const_nhds (x := a)).sub hl.norm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds ?_ ?_
    · intro n
      have he := (div_lt_iff₀ (norm_pos_iff.mpr (hd n))).mp (Int.lt_floor_add_one (a/‖d n‖))
      change a-‖d n‖ ≤ (m n:ℝ)*‖d n‖
      unfold m
      linarith
    · intro n
      exact (le_div_iff₀ (norm_pos_iff.mpr (hd n))).mp (Int.floor_le _)
  apply (ht.smul hw).congr
  intro n
  simp only [unitStep,smul_smul,mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hd n)),
    mul_one,Int.cast_smul_eq_zsmul,m]

end PlanarTiling.Shift
