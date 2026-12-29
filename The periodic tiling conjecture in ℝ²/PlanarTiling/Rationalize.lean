import PlanarTiling.Plane
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Closed integer-invariant multiplier orbits contain rational points. -/
noncomputable section
namespace PlanarTiling.Rationalize
open Set Filter Topology
variable {ι : Type} [Fintype ι]

open Classical in
def rationalCoords (x : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i => ∃ r : ℚ, x i = (r:ℝ)

theorem rat_mem (x : ι → ℝ) (i : ι) :
    i ∈ rationalCoords x ↔ ∃ r : ℚ, x i = (r:ℝ) := by
  classical
  simp [rationalCoords]

theorem common_den (x : ι → ℝ) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ i ∈ rationalCoords x, ∃ z : ℤ, (Q:ℝ) * x i = z := by
  classical
  have a : ∀ i : ι, ∃ r : ℚ, i ∈ rationalCoords x → x i = (r:ℝ) := by
    intro i
    by_cases h : i ∈ rationalCoords x
    · obtain ⟨r,hr⟩ := (rat_mem x i).mp h
      exact ⟨r,fun _ => hr⟩
    · exact ⟨0,fun e => (h e).elim⟩
  choose r hr using a
  let Q := ∏ i : ι, (r i).den
  refine ⟨Q,Finset.prod_pos (fun i _ => (r i).den_pos),?_⟩
  intro i hi
  obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem (fun j => (r j).den) (Finset.mem_univ i)
  refine ⟨(k:ℤ)*(r i).num,?_⟩
  rw [hr i hi,Rat.cast_def,show Q = _ from hk]
  have hn : ((r i).den:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (r i).den_ne_zero
  push_cast
  field_simp

def residue (x : ι → ℝ) (q Q n : ℕ) (i : ι) : ℝ :=
  Int.fract ((n:ℝ)*q*Q*x i)

theorem residue_eq_zero {x : ι → ℝ} {Q : ℕ}
    (hQ : ∀ i ∈ rationalCoords x, ∃ z : ℤ, (Q:ℝ) * x i = z)
    (q n : ℕ) {i : ι} (hi : i ∈ rationalCoords x) : residue x q Q n i = 0 := by
  obtain ⟨z,hz⟩ := hQ i hi
  rw [residue,mul_assoc,hz,show (n:ℝ)*q*z = ((n*q*z:ℤ):ℝ) by push_cast; rfl,
    Int.fract_intCast]

omit [Fintype ι] in
theorem residue_delta (x : ι → ℝ) (q Q : ℕ) {n m : ℕ} (hn : n < m) :
    ∃ k : ℕ, 0 < k ∧ ∃ z : ι → ℤ, ∀ i, (residue x q Q m - residue x q Q n) i =
      (k:ℝ)*q*Q*x i + (z i:ℝ) := by
  refine ⟨m-n,Nat.sub_pos_of_lt hn,fun i => ⌊(n:ℝ)*q*Q*x i⌋ - ⌊(m:ℝ)*q*Q*x i⌋,?_⟩
  intro i
  simp only [Pi.sub_apply,residue,Int.fract,Int.cast_sub,Nat.cast_sub hn.le]
  ring

variable {S : Set (ι → ℝ)}
def Progression (S : Set (ι → ℝ)) (q : ℕ) : Prop :=
  ∀ x ∈ S, ∀ (k : ℕ) (z : ι → ℤ),
    (fun i => (1+(k:ℝ)*q) * x i + (z i:ℝ)) ∈ S

theorem increments {q : ℕ} (hq : 0 < q) (hp : Progression S q)
    {x : ι → ℝ} (hx : x ∈ S) {j : ι} (hj : j ∉ rationalCoords x) :
    ∃ u : ℕ → (ι → ℝ), Tendsto u atTop (𝓝 0) ∧
    (∀ n, u n ≠ 0) ∧ (∀ n i, i ∈ rationalCoords x → u n i = 0) ∧
    (∀ n (k : ℕ), x + (k:ℝ) • u n ∈ S) := by
  obtain ⟨Q,hQ,hden⟩ := common_den x
  have hb (n : ℕ) : residue x q Q n ∈ Icc (0 : ι → ℝ) 1 :=
    ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩
  obtain ⟨a,_,f,hf,ha⟩ := isCompact_Icc.tendsto_subseq hb
  let u := fun n : ℕ => residue x q Q (f (n+1)) - residue x q Q (f n)
  refine ⟨u,?_,?_,?_,?_⟩
  · simpa only [u,Function.comp_def,sub_self] using
      (ha.comp (tendsto_add_atTop_nat 1)).sub ha
  · intro n he
    obtain ⟨k,hk,z,hz⟩ := residue_delta x q Q (hf (Nat.lt_succ_self n))
    have e : (k:ℝ)*q*Q*x j + z j = 0 := (hz j).symm.trans (congrFun he j)
    apply hj
    refine (rat_mem x j).mpr ⟨-(z j:ℚ)/((k:ℚ)*q*Q),?_⟩
    have hn : (k:ℝ)*q*Q ≠ 0 := by positivity
    push_cast
    rw [eq_div_iff hn]
    linarith only [e]
  · intro n i hi
    simp only [u,Pi.sub_apply,residue_eq_zero hden _ _ hi,sub_self]
  · intro n m
    obtain ⟨k,_,z,hz⟩ := residue_delta x q Q (hf (Nat.lt_succ_self n))
    have e : x + (m:ℝ) • u n =
        (fun i => (1+((m*k*Q:ℕ):ℝ)*q) * x i + (((m:ℤ)*z i : ℤ):ℝ)) := by
      funext i
      simp only [u,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hz,Nat.cast_mul,Int.cast_mul,
        Int.cast_natCast]
      ring
    rw [e]
    exact hp _ hx _ (fun i => (m:ℤ)*z i)

theorem floor_scale {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (h : Tendsto a atTop (𝓝 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => (⌊t/a n⌋₊:ℝ)*a n) atTop (𝓝 t) := by
  have b (n : ℕ) :
      0 ≤ t - (⌊t/a n⌋₊:ℝ)*a n ∧ t - (⌊t/a n⌋₊:ℝ)*a n ≤ a n := by
    have l := (le_div_iff₀ (ha n)).mp (Nat.floor_le (div_nonneg ht (ha n).le))
    have r := (div_lt_iff₀ (ha n)).mp (Nat.lt_floor_add_one (t/a n))
    exact ⟨sub_nonneg.mpr l,by linarith only [r]⟩
  have g := squeeze_zero (fun n => (b n).1) (fun n => (b n).2) h
  simpa only [sub_sub_cancel,sub_zero] using (tendsto_const_nhds (x := t)).sub g

theorem ray (hc : IsClosed S) {x : ι → ℝ} {u : ℕ → (ι → ℝ)}
    (hu : Tendsto u atTop (𝓝 0)) (hn : ∀ n, u n ≠ 0)
    (hz : ∀ n i, i ∈ rationalCoords x → u n i = 0)
    (hm : ∀ n (k : ℕ), x + (k:ℝ) • u n ∈ S) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ (∀ i ∈ rationalCoords x, v i = 0) ∧
      ∀ t : ℝ, 0 ≤ t → x+t • v ∈ S := by
  let d := fun n => ‖u n‖⁻¹ • u n
  have hd (n : ℕ) : d n ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    simp only [d,norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn n))]
  obtain ⟨v,hv,f,hf,h⟩ := (isCompact_sphere _ _).tendsto_subseq hd
  refine ⟨v,?_,?_,?_⟩
  · intro e
    simp [e] at hv
  · intro i hi
    apply tendsto_nhds_unique (tendsto_pi_nhds.mp h i)
    simpa only [Function.comp_def,d,Pi.smul_apply,hz _ _ hi,smul_zero]
      using (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))
  · intro t ht
    have hz' := tendsto_zero_iff_norm_tendsto_zero.mp (hu.comp hf.tendsto_atTop)
    have hb := floor_scale (fun n => norm_pos_iff.mpr (hn (f n))) hz' ht
    apply hc.mem_of_tendsto ((tendsto_const_nhds (x := x)).add (hb.smul h))
    apply Eventually.of_forall
    intro n
    simp only [Function.comp_def,d,smul_smul,mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hn (f n))),mul_one]
    exact hm _ _

theorem line_integer (x a : ℝ) (ha : a ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ z : ℤ, x+t*a = z := by
  rcases ha.lt_or_gt with h|h
  · refine ⟨((⌊x⌋:ℝ)-x)/a,div_nonneg_of_nonpos (sub_nonpos.mpr (Int.floor_le x)) h.le,⌊x⌋,?_⟩
    rw [div_mul_cancel₀ _ ha,add_sub_cancel]
  · refine ⟨((⌈x⌉:ℝ)-x)/a,div_nonneg (sub_nonneg.mpr (Int.le_ceil x)) h.le,⌈x⌉,?_⟩
    rw [div_mul_cancel₀ _ ha,add_sub_cancel]

theorem improve {q : ℕ} (hq : 0 < q) (hp : Progression S q) (hc : IsClosed S)
    {x : ι → ℝ} (hx : x ∈ S) {j : ι} (hj : j ∉ rationalCoords x) :
    ∃ y ∈ S, rationalCoords x ⊂ rationalCoords y := by
  obtain ⟨u,hu,hn,hz,hm⟩ := increments hq hp hx hj
  obtain ⟨v,hv,hρ,ht⟩ := ray hc hu hn hz hm
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  obtain ⟨t,h0,z,he⟩ := line_integer (x i) (v i) hi
  have hsub : rationalCoords x ⊆ rationalCoords (x+t • v) := by
    intro k hk
    apply (rat_mem _ _).mpr
    simpa only [Pi.add_apply,Pi.smul_apply,hρ k hk,smul_zero,add_zero] using
      (rat_mem x k).mp hk
  refine ⟨_,ht t h0,(Finset.ssubset_iff_of_subset hsub).mpr ⟨i,?_,fun e => hi (hρ i e)⟩⟩
  apply (rat_mem _ _).mpr
  refine ⟨(z:ℚ),?_⟩
  simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Rat.cast_intCast] using he

theorem rational_point {q : ℕ} (hq : 0 < q) (hp : Progression S q)
    (hc : IsClosed S) (hne : S.Nonempty) :
    ∃ x ∈ S, ∀ i, ∃ r : ℚ, x i = (r:ℝ) := by
  classical
  obtain ⟨_,⟨x,hx,rfl⟩,hmax⟩ := Set.exists_max_image (rationalCoords '' S)
    Finset.card (Set.toFinite _) (hne.image _)
  refine ⟨x,hx,fun i => (rat_mem x i).mp ?_⟩
  by_contra hi
  obtain ⟨y,hy,e⟩ := improve hq hp hc hx hi
  exact (Finset.card_lt_card e).not_ge (hmax _ ⟨y,hy,rfl⟩)

theorem grid_point {q : ℕ} (hq : 0 < q) (hp : Progression S q)
    (hc : IsClosed S) (hne : S.Nonempty) :
    ∃ x ∈ S, ∃ H : ℕ, 0 < H ∧ ∀ i, ∃ z : ℤ, (H:ℝ)*x i = z := by
  obtain ⟨x,hx,hr⟩ := rational_point hq hp hc hne
  obtain ⟨H,hH,hz⟩ := common_den x
  exact ⟨x,hx,H,hH,fun i => hz i ((rat_mem x i).mpr (hr i))⟩

end PlanarTiling.Rationalize
