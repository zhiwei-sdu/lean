import PlanarTiling.DifferentialAction
import PlanarTiling.PairTaylor

/-! Polynomial actions preserve local identities and the finite-order
condition on every compact window. -/
noncomputable section
namespace PlanarTiling.Distribution
open Function Coordinates
variable {U : Region} {b : Plane} {T : Dual U}
    {I : Type} [Fintype I] {F : I → Dual U} {h : ℕ → I → Plane}
attribute [local instance] actionModule action_tower
open Filter

theorem first_smul (T : Dual U) : x₁ • T = gen U e₁ T := by
  rw [action_apply,action_first]

theorem second_smul (T : Dual U) : x₂ • T = gen U e₂ T := by
  rw [action_apply,action_second]

theorem LocalZero.scale (he : LocalZero F h) (z : ℂ) :
    LocalZero (fun i => z • F i) h := by
  intro K hk hu
  filter_upwards [he _ hk hu] with n hn
  intro f hf
  have hm (T : Dual U) (g : Scalar) : pair (z • T) g = z * pair T g := by
    simpa using pair_combination T T z 0 g
  simp only [hm,← Finset.mul_sum,hn f hf,mul_zero]

theorem LocalZero.add {G : I → Dual U} (he : LocalZero F h) (hg : LocalZero G h) :
    LocalZero (fun i => F i + G i) h := by
  intro K hk hu
  filter_upwards [he _ hk hu,hg _ hk hu] with n hn hn'
  intro f hf
  have hm (T W : Dual U) (g : Scalar) : pair (T+W) g = pair T g + pair W g := by
    simpa using pair_combination T W 1 1 g
  simp only [hm,Finset.sum_add_distrib,hn f hf,hn' f hf,add_zero]

theorem LocalZero.genOp (he : LocalZero F h) (ho : IsOpen U) (hs : Shrink h) (b : Plane) :
    LocalZero (fun i => gen U b (F i)) h := by
  have hh := (he.deriv ho hs b).scale (-1)
  simpa only [neg_smul,one_smul,derivative,LinearMap.neg_apply,neg_neg,gen] using hh

theorem LocalZero.polynomial (he : LocalZero F h) (ho : IsOpen U) (hs : Shrink h) (q : R) :
    LocalZero (fun i => q • F i) h := by
  refine coordinate_induction (fun q => LocalZero (fun i => q • F i) h) ?_ ?_ ?_ ?_ q
  · intro z
    simp only [action_const]; exact he.scale _
  · intro p q hp hq
    simp only [add_smul]; exact hp.add hq
  · intro p hp
    simp only [mul_smul,first_smul]; exact hp.genOp ho hs _
  intro p hp
  simp only [mul_smul,second_smul]; exact hp.genOp ho hs _

theorem regular_zero (U : Region) : Regular (0 : Dual U) := by
  intro K hk hu
  refine ⟨0,0,le_rfl,fun f hf B _ _ => ?_⟩
  simp only [pair_eq _ (show f ∈ tests U from ⟨_,hk,hu,hf⟩),LinearMap.zero_apply,
    norm_zero,zero_mul,le_refl]

theorem Regular.polynomial (ht : Regular T) (q : R) : Regular (q • T) := by
  refine coordinate_induction (fun q => Regular (q • T)) ?_ ?_ ?_ ?_ q
  · intro z
    rw [action_const]; exact ht.scale _
  · intro p q hp hq
    rw [add_smul]; exact hp.add hq
  · intro p hp
    rw [mul_smul,first_smul]; exact hp.generator _
  intro p hp
  rw [mul_smul,second_smul]; exact hp.generator _

end PlanarTiling.Distribution
