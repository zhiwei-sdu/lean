import PlanarTiling.JetTaylor

/-! Taylor expansion for distributional translations, uniformly in
both the small common translation and the small increment. -/
noncomputable section
namespace PlanarTiling.Distribution
open Set Function Metric Filter Topology
open scoped ContDiff Pointwise
variable {U K H : Region} {v w : Plane} {f g : Plane → ℂ}
variable {T : Dual U} {m : ℕ} {B C : ℝ}

theorem pair_combination (S T : Dual U) (a b : ℂ) (f : Scalar) :
    pair (a • S + b • T) f = a * pair S f + b * pair T f := by
  by_cases h : f ∈ tests U
  · rw [pair_eq _ h,pair_eq _ h,pair_eq _ h]
    rfl
  simp [pair,h]

theorem power_bound (ho : IsOpen U) (hr : Regular T) (hf : f ∈ tests U) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in 𝓝 (0:Plane), ∀ v : Plane,
      ‖pair ((gen U v ^ m) T) (trans w f)‖ ≤ C * ‖v‖^m := by
  induction m generalizing T with
  | zero =>
    refine ⟨‖pair T f‖ + 1,by positivity,?_⟩
    have hh : Tendsto (fun y => ‖pair T (trans y f)‖) (𝓝 0) (𝓝 ‖pair T f‖) := by
      simpa only [trans_zero] using (pair_continuous ho hr hf).tendsto.norm
    filter_upwards [hh.eventually (gt_mem_nhds (lt_add_one _))] with w hw v
    rw [pow_zero,pow_zero,mul_one]
    exact hw.le
  | succ m ih =>
    obtain ⟨A,hA,ha⟩ := ih (hr.generator e₁)
    obtain ⟨B,hB,hb⟩ := ih (hr.generator e₂)
    refine ⟨A+B,add_nonneg hA hB,?_⟩
    filter_upwards [ha,hb] with w hw hw' v
    rw [pow_succ,Module.End.mul_apply,gen_components T v,map_add,map_smul,map_smul,pair_combination]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,pow_succ,add_mul,← mul_assoc,
      ← mul_assoc B]
    apply add_le_add
    · rw [mul_comm _ ‖v‖]
      exact mul_le_mul (norm_fst_le v) (hw v) (norm_nonneg _) (norm_nonneg _)
    rw [mul_comm _ ‖v‖]
    exact mul_le_mul (norm_snd_le v) (hw' v) (norm_nonneg _) (norm_nonneg _)

def jetSum (m : ℕ) (v : Plane) (T : Dual U) : Dual U :=
  ∑ k ∈ Finset.range (m+1), (1/(k.factorial:ℂ)) • (gen U v ^ k) T

theorem jetSum_pair (T : Dual U) (m : ℕ) (v : Plane) (hf : f ∈ tests U) :
    pair (jetSum m v T) f =
    ∑ k ∈ Finset.range (m+1), (1/(k.factorial:ℝ)) • pair ((gen U v ^ k) T) f := by
  simp only [pair_eq _ hf,jetSum,LinearMap.sum_apply,LinearMap.smul_apply,Complex.real_smul,
    Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_one,smul_eq_mul]

theorem pair_taylor (ho : IsOpen U) (hr : Regular T) (hf : f ∈ tests U) (m : ℕ) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ w v : Plane, ‖w‖ + ‖v‖ < r →
      ‖pair T (trans (w+v) f) - pair (jetSum m v T) (trans w f)‖ ≤ C * ‖v‖^(m+1) := by
  obtain ⟨K,hk,h,δ,hd,hu⟩ := test_buffer ho hf
  obtain ⟨C,hC,hc⟩ := power_bound ho hr hf (m+1)
  obtain ⟨r,hp,hs⟩ := Metric.mem_nhds_iff.mp hc
  refine ⟨C,min r δ,hC,lt_min hp hd,fun w v hv => ?_⟩
  have ht (t : ℝ) (h' : t ∈ Icc (0:ℝ) 1) : ‖w+t • v‖ < min r δ := by
    refine (norm_add_le _ _).trans_lt (lt_of_le_of_lt (add_le_add le_rfl ?_) hv)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h'.1]
    exact mul_le_of_le_one_left (norm_nonneg _) h'.2
  have hmem : trans w f ∈ tests U :=
    ⟨_,hk.cthickening,hu,h.translated ((le_add_of_nonneg_right (norm_nonneg v)).trans
      (lt_min_iff.mp hv).2.le)⟩
  let F := fun k (t : ℝ) => pair ((gen U v ^ k) T) (trans (w+t • v) f)
  have hh := chain_bound (F := F) m
    (fun t ht' => chain_jet hr hk h hu (lt_min_iff.mp (ht t ht')).2)
    (fun t ht' => hs (show w+t • v ∈ ball (0:Plane) r by
      rw [mem_ball,dist_zero_right]; exact (lt_min_iff.mp (ht t ht')).1) v)
  rw [jetSum_pair _ _ _ hmem]
  simpa only [F,pow_zero,Module.End.one_apply,one_smul,zero_smul,add_zero] using hh

end PlanarTiling.Distribution
