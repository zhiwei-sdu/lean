import PlanarTiling.PairTaylor

/-! Divide the tested Taylor error through order m by the m-th power of
the step size. The resulting error tends to zero. -/
noncomputable section
namespace PlanarTiling.Distribution
open Set Function Metric Filter Topology
open scoped ContDiff Pointwise
variable {U K H : Region} {v w : Plane} {f g : Plane → ℂ}
variable {T : Dual U} {m : ℕ} {B C : ℝ}
variable {I : Type} [Fintype I] {F : I → Dual U} {h : ℕ → I → Plane}
variable {d : ℕ → ℝ} {a : I → Plane}

theorem power_scale (T : Dual U) (v : Plane) (t : ℝ) (n : ℕ) :
    (gen U (t • v) ^ n) T = ((t:ℂ)^n) • ((gen U v ^ n) T) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,ih,gen_scale,map_smul,pow_succ' (t:ℂ),mul_smul,
      pow_succ' (gen U v),Module.End.mul_apply]

theorem small_taylor (ho : IsOpen U) (hr : Regular T) (φ : tests U)
    (v : Plane) (m : ℕ) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => (pair T (trans (d n • v) φ.val) - jetSum m (d n • v) T φ) /
      (d n:ℂ)^m) atTop (𝓝 0) := by
  obtain ⟨C,r,_,hr',he⟩ := pair_taylor ho hr φ.property m
  have hs : Tendsto (fun n => d n • v) atTop (𝓝 0) := by simpa using hd.smul_const v
  have ht : Tendsto (fun n => C * ‖v‖^(m+1) * ‖d n‖) atTop (𝓝 0) := by
    simpa using hd.norm.const_mul (C * ‖v‖^(m+1))
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hs.eventually (ball_mem_nhds _ hr')] with n hn
  have hh := he 0 (d n • v) (by simpa only [norm_zero,zero_add,dist_zero_right] using hn)
  rw [zero_add,trans_zero,pair_eq _ φ.property,norm_smul,mul_pow] at hh
  rw [norm_div,norm_pow,Complex.norm_real]
  by_cases h : d n = 0
  · cases m with
    | zero => simpa [h] using hh
    | succ m => simp [h]
  rw [div_le_iff₀ (by positivity)]
  exact hh.trans_eq (by ring)

def moment (F : I → Dual U) (a : I → Plane) (m : ℕ) : Dual U :=
  ∑ i, (gen U (a i) ^ m) (F i)

theorem jet_identity (F : I → Dual U) (a : I → Plane) (m : ℕ) (t : ℝ) :
    ∑ i, jetSum m (t • a i) (F i) =
      ∑ k ∈ Finset.range (m+1), ((1/(k.factorial:ℂ)) * (t:ℂ)^k) • moment F a k := by
  simp only [jetSum,power_scale,smul_smul,moment,Finset.smul_sum]
  rw [Finset.sum_comm]

theorem LocalZero.moments (ho : IsOpen U) (hr : ∀ i, Regular (F i))
    (hd : Tendsto d atTop (𝓝 0)) (hn : ∀ n, d n ≠ 0)
    (he : LocalZero F (fun n i => d n • a i)) (m : ℕ) :
    moment F a m = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    apply LinearMap.ext
    intro φ
    let err := fun i n => (pair (F i) (trans (d n • a i) φ.val) -
      jetSum m (d n • a i) (F i) φ) / (d n:ℂ)^m
    have hh := tendsto_finset_sum (f := err) (a := fun _ => (0:ℂ)) Finset.univ
      fun i _ => small_taylor ho (hr i) φ (a i) m hd
    rw [Finset.sum_const_zero] at hh
    have hs : (fun n => ∑ i, err i n) =ᶠ[atTop]
        fun _ => -((1/(m.factorial:ℂ)) * (moment F a m φ)) := by
      filter_upwards [he.test φ.property] with n h
      have hx : (∑ k ∈ Finset.range m, (1/(k.factorial:ℂ) * (d n:ℂ)^k) • moment F a k) = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [ih k (Finset.mem_range.mp hk),smul_zero]
      simp only [err,← Finset.sum_div,Finset.sum_sub_distrib,h,zero_sub]
      rw [← LinearMap.sum_apply,jet_identity,Finset.sum_range_succ,hx,zero_add,
        LinearMap.smul_apply,smul_eq_mul]
      have h0 : (d n:ℂ)^m ≠ 0 := pow_ne_zero m (Complex.ofReal_ne_zero.mpr (hn n))
      field_simp
    have ht := tendsto_nhds_unique hs.tendsto hh
    exact (mul_eq_zero.mp (neg_eq_zero.mp ht)).resolve_left
      (one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))

end PlanarTiling.Distribution
