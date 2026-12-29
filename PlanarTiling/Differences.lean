import PlanarTiling.Frobenius

/-! Eliminating one summand at a time in dilated equations. We keep
the distinguished term separate so the result also works with repeated labels. -/
noncomputable section
namespace PlanarTiling.Shift
open AddMonoidAlgebra
variable {I G : Type*} [AddCommGroup G]

def delta (u : G) : RingOf ℤ G := 1 - single u 1

def differences (s : Finset I) (v : I → G) : RingOf ℤ G := ∏ i ∈ s, delta (v i)

theorem delta_apply (u : G) (f : G → ℤ) (x : G) :
    act (delta u) f x = f x - f (x+u) := by
  rw [delta,act_sub,act_one,act_single,one_mul]

theorem act_scale (p : RingOf ℤ G) (f : G → ℤ) (x : G) (a : ℤ) :
    act p (fun y => a * f y) x = a * act p f x := by
  induction p using Finsupp.induction₂ with
  | zero => rw [act_zero,act_zero,mul_zero]
  | add_single g r b _ _ ih =>
    let b' : RingOf ℤ G := b
    change act b' (fun y => a * f y) x = a * act b' f x at ih
    change act (b'+single g r) (fun y => a * f y) x = a * act (b'+single g r) f x
    rw [act_add,act_add,ih,act_single,act_single,mul_add,mul_left_comm r]

theorem eliminate (s : Finset I) (v : I → G) (g : I → G → ℤ) (f : G → ℤ)
    (h : ∀ (k : ℕ) (x : G), f x + ∑ i ∈ s, g i (x+k • v i) = 0) :
    act (differences s v) f = 0 := by
  classical
  induction s using Finset.induction_on generalizing g f with
  | empty =>
    funext x
    simpa only [differences,Finset.prod_empty,act_one,Pi.zero_apply,
      Finset.sum_empty,add_zero] using h 0 x
  | @insert a s ha ih =>
    let b := fun i y => g i (y+v i) - g i (y+v a)
    have hs : ∀ (k : ℕ) (x : G), act (delta (v a)) f x +
        ∑ i ∈ s, b i (x+k • v i) = 0 := by
      intro k x
      have h₁ := h (k+1) x
      have h₂ := h k (x+v a)
      rw [Finset.sum_insert ha] at h₁ h₂
      simp only [succ_nsmul,← add_assoc] at h₁
      simp only [add_right_comm x (v a)] at h₂
      simp only [delta_apply,b,Finset.sum_sub_distrib]
      linear_combination h₁ - h₂
    funext x
    rw [differences,Finset.prod_insert ha,mul_comm,act_mul]
    exact congrFun (ih b _ hs) x

theorem product_of_progression [DecidableEq I] {s : Finset I} {w : I → ℤ} {v : I → G}
    {f : G → ℤ} (a : I) (ha : a ∈ s) (hne : w a ≠ 0) (m : ℕ)
    (h : ∀ k : ℕ, act (mask ℤ s w (fun i => (1+k*m) • v i)) f = 0) :
    act (differences (s.erase a) (fun i => m • (v i-v a))) f = 0 := by
  let r := fun i => m • (v i - v a)
  let g := fun i x => w i * f (x+(v i-v a))
  have hs (k : ℕ) (x : G) :
      w a * f x + ∑ i ∈ s.erase a, g i (x+k • r i) = 0 := by
    have H := congrFun (h k) (x-(1+k*m) • v a)
    rw [mask_apply,← Finset.add_sum_erase _ _ ha,sub_add_cancel,Pi.zero_apply] at H
    simp only [Int.cast_id] at H
    rw [← H]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold g r
    congr 2
    rw [add_smul,one_smul,add_smul,one_smul,mul_smul,mul_smul,smul_sub,smul_sub]
    abel
  have H := eliminate (s.erase a) r g (fun y => w a * f y) hs
  funext x
  have h' := congrFun H x
  rw [act_scale,Pi.zero_apply] at h'
  exact (mul_eq_zero.mp h').resolve_left hne

theorem product_of_mask [DecidableEq I] {s : Finset I} {w : I → ℤ} {v : I → G}
    {f : G → ℤ} {B : ℕ} (hf : ∀ x, (f x).natAbs ≤ B)
    (h : act (mask ℤ s w v) f = 0) (a : I) (ha : a ∈ s) (hne : w a ≠ 0) :
    act (differences (s.erase a) (fun i => (mass s w * B).factorial • (v i-v a))) f = 0 :=
  product_of_progression a ha hne _ (progression hf h)

end PlanarTiling.Shift
