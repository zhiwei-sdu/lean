import PlanarTiling.DistributionIdentity

/-! On the dual, the infinitesimal generator for translating the test
has the opposite sign from the distributional derivative. -/
noncomputable section
namespace PlanarTiling.Distribution
open Set Function Metric Filter Topology
open scoped ContDiff Pointwise
variable {U K H : Region} {v w : Plane} {f g : Plane → ℂ}
variable {T : Dual U} {m : ℕ} {B C : ℝ}

def gen (U : Region) (v : Plane) : Module.End ℂ (Dual U) := (testD U v).dualMap

theorem gen_apply (T : Dual U) (v : Plane) (φ : tests U) :
    gen U v T φ = T (testD U v φ) := rfl

theorem gen_comm (U : Region) (v w : Plane) : Commute (gen U v) (gen U w) := by
  apply LinearMap.ext
  intro T
  apply LinearMap.ext
  intro φ
  exact congrArg T (LinearMap.congr_fun (testD_comm U w v).eq φ)

theorem gen_pair (T : Dual U) (hf : f ∈ tests U) (v : Plane) :
    pair (gen U v T) f = pair T (partialD v f) := by
  rw [pair_eq _ hf,pair_eq _ (derivative_test ⟨f,hf⟩ _)]
  rfl

theorem gen_components (T : Dual U) (v : Plane) :
    gen U v T = (v.1:ℂ) • gen U e₁ T + (v.2:ℂ) • gen U e₂ T := by
  apply LinearMap.ext
  intro φ
  have h := pair_direction T φ.property v
  have e (w : Plane) : pair T (partialD w φ.val) = gen U w T φ :=
    pair_eq T (derivative_test φ w)
  rw [e,e,e] at h
  exact h

theorem gen_sub (T : Dual U) (v w : Plane) :
    gen U (v-w) T = gen U v T - gen U w T := by
  rw [gen_components T (v-w),gen_components T v,gen_components T w]
  simp only [Prod.fst_sub,Prod.snd_sub,Complex.ofReal_sub,sub_smul]
  abel

theorem gen_scale (T : Dual U) (v : Plane) (t : ℝ) :
    gen U (t • v) T = (t:ℂ) • gen U v T := by
  rw [gen_components T (t • v),gen_components T v]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Complex.ofReal_mul,smul_add,smul_smul]

theorem Regular.add {S : Dual U} (ht : Regular T) (hs : Regular S) : Regular (T+S) := by
  intro K hk hu
  obtain ⟨m,C,hC,h⟩ := ht K hk hu
  obtain ⟨n,D,hD,g⟩ := hs K hk hu
  refine ⟨max m n,C+D,add_nonneg hC hD,fun f hf B hB hj => ?_⟩
  have he : pair (T+S) f = pair T f + pair S f := by
    simp only [pair_eq _ (show f ∈ tests U from ⟨K,hk,hu,hf⟩),LinearMap.add_apply]
  rw [he,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h f hf B hB (hj.truncate (le_max_left _ _)))
    (g f hf B hB (hj.truncate (le_max_right _ _))))

theorem Regular.scale (ht : Regular T) (z : ℂ) : Regular (z • T) := by
  intro K hk hu
  obtain ⟨m,C,hC,h⟩ := ht K hk hu
  refine ⟨m,‖z‖*C,by positivity,fun f hf B hB hj => ?_⟩
  have he : pair (z • T) f = z * pair T f := by
    rw [pair_eq _ (show f ∈ tests U from ⟨K,hk,hu,hf⟩),pair_eq T (show f ∈ tests U from
      ⟨K,hk,hu,hf⟩)]
    rfl
  rw [he,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _ hf _ hB hj) (norm_nonneg _)

theorem Regular.generator (ht : Regular T) (v : Plane) : Regular (gen U v T) := by
  have hx := ht.dX.scale (-1)
  have hy := ht.dY.scale (-1)
  simp only [neg_smul,one_smul,derivative,LinearMap.neg_apply,neg_neg] at hx hy
  rw [gen_components]
  exact (hx.scale _).add (hy.scale _)

theorem Regular.power (ht : Regular T) (v : Plane) (n : ℕ) :
    Regular ((gen U v ^ n) T) := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    rw [pow_succ']
    exact ih.generator v

end PlanarTiling.Distribution
