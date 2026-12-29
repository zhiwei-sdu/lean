import PlanarTiling.Relations

/-! A finite dictionary of pieces may occur in any order and with
multiplicities in the local equations. -/
noncomputable section
namespace PlanarTiling.Shift
open AddMonoidAlgebra

variable {I J : Type*} {F : Config} {U : I → Config} {s : Finset I}
    {H : Pol} {V : I → Pol}

theorem Preserves.sum (hp : Preserves F U s H V)
    (t : Finset J) (c : J → I) (hc : ∀ j ∈ t, c j ∈ s) (a : Pol) (w : J → Pol)
    (h : act a F + ∑ j ∈ t, act (w j) (U (c j)) = 0) :
    a * H + ∑ j ∈ t, w j * V (c j) = 0 := by
  classical
  let q := fun i => ∑ j ∈ t, if c j = i then w j else 0
  have he : (∑ i ∈ s, act (q i) (U i)) = ∑ j ∈ t, act (w j) (U (c j)) := by
    funext x
    simp only [Finset.sum_apply,q,act_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_eq_single_of_mem (c j) (hc j hj),if_pos rfl]
    intro i _ hi
    rw [if_neg (Ne.symm hi),act_zero]
  have e : (∑ i ∈ s, q i * V i) = ∑ j ∈ t, w j * V (c j) := by
    simp only [q,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_eq_single_of_mem (c j) (hc j hj),if_pos rfl]
    intro i _ hi
    rw [if_neg (Ne.symm hi),zero_mul]
  rw [← e]
  exact hp a q (he.symm ▸ h)

theorem Preserves.zero_sum (hp : Preserves F U s H V)
    (t : Finset J) (c : J → I) (hc : ∀ j ∈ t, c j ∈ s) (w : J → Pol)
    (h : ∀ x, ∑ j ∈ t, act (w j) (U (c j)) x = 0) :
    ∑ j ∈ t, w j * V (c j) = 0 := by
  have he : act (0:Pol) F + ∑ j ∈ t, act (w j) (U (c j)) = 0 := by
    funext x
    simp only [Pi.add_apply,act_zero,zero_add,Finset.sum_apply,h,Pi.zero_apply]
  simpa only [zero_mul,zero_add] using hp.sum t c hc 0 w he

theorem Preserves.total (hp : Preserves F U s H V)
    (t : Finset J) (c : J → I) (hc : ∀ j ∈ t, c j ∈ s) (w : J → Pol)
    (h : ∀ x, ∑ j ∈ t, act (w j) (U (c j)) x = F x) :
    ∑ j ∈ t, w j * V (c j) = H := by
  have he : act (-1:Pol) F + ∑ j ∈ t, act (w j) (U (c j)) = 0 := by
    funext x
    simp only [Pi.add_apply,Finset.sum_apply,h,Pi.zero_apply]
    rw [← zero_sub (1:Pol),act_sub,act_zero,act_one,zero_sub,neg_add_cancel]
  have he' := hp.sum t c hc _ w he
  rw [neg_one_mul,neg_add_eq_zero] at he'
  exact he'.symm

theorem polynomial_product {f : Config} {B : ℕ} (hf : ∀ x, (f x).natAbs ≤ B)
    {H : Pol} (hn : H ≠ 0) (h : act H f = 0) :
    ∃ (s : Finset Plane) (v : Plane → Plane), (∀ i ∈ s, v i ≠ 0) ∧
      act (differences s v) f = 0 := by
  classical
  obtain ⟨a,ha⟩ := Finsupp.support_nonempty_iff.mpr hn
  have he : act (mask ℤ H.support (fun i => H i) id) f = 0 := by rw [as_mask,h]
  refine ⟨_,_,?_,product_of_mask hf he a ha (Finsupp.mem_support_iff.mp ha)⟩
  intro i hi
  exact smul_ne_zero (Nat.factorial_pos _).ne' (sub_ne_zero.mpr (Finset.mem_erase.mp hi).1)

end PlanarTiling.Shift
