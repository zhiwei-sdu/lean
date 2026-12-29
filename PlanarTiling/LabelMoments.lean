import PlanarTiling.CarrierLabels
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Polynomial moments of an additive label against each translated test. -/
noncomputable section
namespace PlanarTiling.Carrier
open Set MeasureTheory Measure Function Filter Topology
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable {μ ν η : Measure G} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure η]
variable {d : C(G,ℝ)}

theorem matches_pow (h : μ ∗ ν = μ ∗ η) (ha : Compatible μ ν d)
    (hb : Compatible μ η d) (n : ℕ) : Matches μ ν η (d^n) := by
  induction n with
  | zero => rw [pow_zero]; exact matches_one h
  | succ n ih => rw [pow_succ']; exact ih.multiply ha hb

theorem Matches.integral_eq {w : C(G,ℝ)} (h : Matches μ ν η w) (f : C(G,ℝ)) :
    ∫ y, w y * avg μ f y ∂ν = ∫ y, w y * avg μ f y ∂η := by
  have e := h f
  rw [avg_weighted,avg_weighted] at e
  simpa only [weighted_apply,zero_add] using DFunLike.congr_fun e 0

theorem labelled_polynomial (h : μ ∗ ν = μ ∗ η) (ha : Compatible μ ν d)
    (hb : Compatible μ η d) (f : C(G,ℝ)) (P : Polynomial ℝ) :
    ∫ y, P.eval (d y) * avg μ f y ∂ν = ∫ y, P.eval (d y) * avg μ f y ∂η := by
  have hc (Q : Polynomial ℝ) : Continuous fun y => Q.eval (d y) * avg μ f y :=
    (Q.continuous.comp d.continuous).mul (avg μ f).continuous
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.eval_add,add_mul]
    rw [integral_add (on_compact (hc P)) (on_compact (hc Q)),
      integral_add (on_compact (hc P)) (on_compact (hc Q)),hP,hQ]
  | monomial n a =>
    have H := (matches_pow h ha hb n).integral_eq f
    simp only [ContinuousMap.pow_apply] at H
    simp only [Polynomial.eval_monomial,mul_assoc,integral_const_mul,H]

end PlanarTiling.Carrier
