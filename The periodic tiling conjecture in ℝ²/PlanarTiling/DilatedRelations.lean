import PlanarTiling.Frobenius
import PlanarTiling.ReduceScalars

/-! A finite translation relation with a constant right hand side
over a field of characteristic p yields relations at all p-power scales. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory
open scoped Pointwise
variable {I : Type} [Fintype I] {K : Type} [Field K]
open PlanarTiling.Shift AddMonoidAlgebra
variable {p : ℕ} [Fact p.Prime] [CharP K p]

theorem ring_char (K : Type) [Field K] (p : ℕ) [CharP K p] :
    CharP (RingOf K ℝ) p := by
  classical
  constructor
  intro n
  let ι : K →+* RingOf K ℝ := singleZeroRingHom
  rw [← map_natCast ι, ← CharP.cast_eq_zero_iff K p n]
  refine ⟨fun h => ?_,fun h => by rw [h,map_zero]⟩
  have e := congrArg (fun a : RingOf K ℝ => a 0) h
  change (single (0:ℝ) (n:K)) 0 = 0 at e
  simpa only [single_apply,if_true] using e

def stencil (b : I → ℝ) (a : I → K) : RingOf K ℝ := ∑ i, single (b i) (a i)

theorem stencil_apply (b : I → ℝ) (a : I → K) (f : ℝ → K) (x : ℝ) :
    act (stencil b a) f x = ∑ i, a i * f (x+b i) := by
  simp only [stencil,act_sum,act_single]

theorem stencil_pow (b : I → ℝ) (a : I → K) (p : ℕ) [Fact p.Prime] [CharP K p] :
    stencil b a ^ p = stencil (fun i => p • b i) (fun i => a i ^ p) := by
  letI : CharP (RingOf K ℝ) p := ring_char K p
  unfold stencil
  rw [← frobenius_def,map_sum]
  simp only [frobenius_def,single_pow]

theorem ae_stencil {b : I → ℝ} {a : I → K} {f : ℝ → K}
    (h : ∃ c, ∀ᵐ x ∂volume, ∑ i, a i * f (x+b i) = c)
    {n : ℕ} (hn : 0 < n) : ∃ c, ∀ᵐ x ∂volume, act (stencil b a ^ n) f x = c := by
  induction n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n ih =>
    by_cases hz : n = 0
    · simpa only [hz,zero_add,pow_one,stencil_apply] using h
    obtain ⟨d,hd⟩ := ih (Nat.pos_of_ne_zero hz)
    have hi (i : I) : ∀ᵐ x ∂volume, act (stencil b a ^ n) f (x+b i) = d := by
      simpa only [sub_neg_eq_add] using
        (measurePreserving_sub_right volume (-b i)).quasiMeasurePreserving.ae hd
    refine ⟨∑ i, a i * d,?_⟩
    filter_upwards [ae_all_iff.mpr hi] with x hx
    rw [pow_succ',act_mul,stencil_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hx]

theorem dilations {b : I → ℝ} {a : I → K} {f : ℝ → K}
    (h : ∃ c, ∀ᵐ x ∂volume, ∑ i, a i * f (x+b i) = c)
    (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) :
    ∃ c, ∀ᵐ x ∂volume, ∑ i, (a i)^(p^k) * f (x+(p^k) • b i) = c := by
  induction k with
  | zero => simpa only [pow_zero,one_smul,pow_one] using h
  | succ k ih =>
    have hh := ae_stencil ih (Fact.out : p.Prime).pos
    simpa only [stencil_pow,stencil_apply,smul_smul,← pow_mul,pow_succ,
      mul_comm p (p^k)] using hh

end PlanarTiling.Frequency
