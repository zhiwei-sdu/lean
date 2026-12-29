import PlanarTiling.TestSpaces
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.MetricSpace.Thickening

/-! Differentiating tests and translating them within a compact window. -/
noncomputable section
namespace PlanarTiling.Distribution
open Set Function Metric Filter Topology
open scoped ContDiff Pointwise
variable {U K H : Region} {v w : Plane} {f g : Plane → ℂ}
variable {x : Plane} {δ : ℝ}

def trans (v : Plane) (f : Scalar) (x : Plane) := f (x+v)

theorem trans_zero (f : Scalar) : trans 0 f = f := by funext x; simp [trans]

theorem trans_add (f : Scalar) (v w : Plane) :
    trans v (trans w f) = trans (v+w) f := by funext x; simp [trans,add_assoc]

theorem Smooth.translated (hf : Smooth f) (v : Plane) : Smooth (trans v f) :=
  ContDiff.comp hf (contDiff_id.add contDiff_const)

theorem On.translated (hf : On K f) (hv : ‖v‖ ≤ δ) :
    On (cthickening δ K) (trans v f) := by
  refine ⟨hf.1.translated _,?_⟩
  intro x hx
  apply mem_cthickening_of_dist_le x (x+v) _ _ (hf.2 hx)
  simpa using hv

theorem partial_trans (f : Scalar) (v w : Plane) :
    partialD v (trans w f) = trans w (partialD v f) := by
  funext x
  unfold partialD trans
  rw [fderiv_comp_add_right]

theorem partial_sub (hf : Smooth f) (hg : Smooth g) (v : Plane) :
    partialD v (f-g) = partialD v f - partialD v g := by
  funext x
  rw [partialD,fderiv_sub (hf.diff x) (hg.diff x)]
  rfl

theorem Smooth.second (hf : Smooth f) (v w x : Plane) :
    partialD v (partialD w f) x = fderiv ℝ (fderiv ℝ f) x v w := by
  have hh : ContDiff ℝ ∞ (fderiv ℝ f) := ContDiff.fderiv_right hf (by simp)
  unfold partialD
  rw [fderiv_clm_apply (hh.differentiable (by simp) x) (differentiableAt_const _),
    fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add]
  rfl

theorem partial_comm (hf : Smooth f) (v w : Plane) :
    partialD v (partialD w f) = partialD w (partialD v f) := by
  funext x
  rw [hf.second,hf.second]
  have h : IsSymmSndFDerivAt ℝ f x :=
    (ContDiff.contDiffAt hf).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)
  exact h v w

theorem testD_comm (U : Region) (v w : Plane) : Commute (testD U v) (testD U w) :=
  LinearMap.ext fun φ => Subtype.ext (partial_comm (test_smooth φ) v w)

theorem derivative_comm (U : Region) (v w : Plane) : Commute (derivative U v) (derivative U w) := by
  apply LinearMap.ext
  intro T
  apply LinearMap.ext
  intro φ
  change - - T (testD U w (testD U v φ)) = - - T (testD U v (testD U w φ))
  exact congrArg (fun ψ => - - T ψ) (LinearMap.congr_fun (testD_comm U w v).eq φ)

open scoped Classical in
def pair (T : Dual U) (f : Scalar) : ℂ := if hf : f ∈ tests U then T ⟨f,hf⟩ else 0

theorem pair_eq (T : Dual U) (hf : f ∈ tests U) : pair T f = T ⟨f,hf⟩ := by
  simp only [pair,dif_pos hf]

theorem pair_sub (T : Dual U) (hf : f ∈ tests U) (hg : g ∈ tests U) :
    pair T (f-g) = pair T f - pair T g := by
  rw [pair_eq T ((tests U).sub_mem hf hg),pair_eq T hf,pair_eq T hg]
  exact map_sub T ⟨f,hf⟩ ⟨g,hg⟩

theorem pair_deriv (T : Dual U) (hf : f ∈ tests U) (v : Plane) :
    pair (derivative U v T) f = -pair T (partialD v f) := by
  rw [pair_eq _ hf,pair_eq _ (derivative_test ⟨f,hf⟩ _)]
  rfl

end PlanarTiling.Distribution
