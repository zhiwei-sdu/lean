import PlanarTiling.RecordElimination
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A complex linear combination of two real coordinates controls
both whenever its slope is nonreal. -/
noncomputable section
namespace PlanarTiling.Flat
open Function Module Asymptotics Filter Topology
variable {δ : SeqR} {a b c : SeqC}

def xCoord (s : ℕ → Plane) : SeqC := fun n => ((s n).1:ℂ)
def yCoord (s : ℕ → Plane) : SeqC := fun n => ((s n).2:ℂ)

def slope (z : ℂ) : Plane →ₗ[ℝ] ℂ where
  toFun v := (v.1:ℂ) + z * v.2
  map_add' := by
    intro v w
    simp only [Prod.fst_add,Prod.snd_add,Complex.ofReal_add]
    ring
  map_smul' := by
    intro a v
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Complex.ofReal_mul,
      RingHom.id_apply,Complex.real_smul]
    ring

theorem slope_bound {z : ℂ} (hz : z.im ≠ 0) :
    ∃ C : ℝ, ∀ v : Plane, ‖v‖ ≤ C * ‖slope z v‖ := by
  have hk : LinearMap.ker (slope z) = ⊥ := by
    apply bot_unique
    intro v hv
    have e : (v.1:ℂ) + z * v.2 = 0 := hv
    have h := congrArg Complex.im e
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      Complex.zero_im,mul_zero,zero_add] at h
    have hy := (mul_eq_zero.mp h).resolve_left hz
    have hx : v.1 = 0 := by simpa only [hy,Complex.ofReal_zero,mul_zero,add_zero,
      Complex.ofReal_eq_zero] using e
    exact Prod.ext hx hy
  obtain ⟨r,hr⟩ := (slope z).exists_leftInverse_of_injective hk
  let R := LinearMap.toContinuousLinearMap r
  refine ⟨‖R‖,fun v => ?_⟩
  have he : R (slope z v) = v := LinearMap.congr_fun hr v
  exact (congrArg norm he.symm).trans_le (R.le_opNorm _)

theorem slope_scale {s : ℕ → Plane} (hs : δ =O[L] s) {z : ℂ} (hz : z.im ≠ 0) :
    δ =O[L] (xCoord s + z • yCoord s) := by
  obtain ⟨C,hC⟩ := slope_bound hz
  exact hs.trans (IsBigO.of_bound C (Eventually.of_forall fun n => hC (s n)))

theorem coord_tiny {s : ℕ → Plane} (hs : Tendsto s L (𝓝 0)) :
    Tiny (xCoord s) ∧ Tiny (yCoord s) := by
  constructor
  · simpa only [Prod.fst_zero,Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hs.fst_nhds)
  simpa only [Prod.snd_zero,Complex.ofReal_zero] using
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hs.snd_nhds)

end PlanarTiling.Flat
