import PlanarTiling.SeparateConfig

/-!
# Appendix B. Separation by torsion classes

Integer coefficients and finitely supported integer-valued functions
allow repetitions, signs and arbitrary integer multiplicities. The proof
uses the dilation progression and backwards propagation in the library.
-/
noncomputable section
namespace PlanarTiling.Paper
open Set Function Filter Shift
open scoped Pointwise Classical

variable {G I : Type*} [AddCommGroup G] {f : G → ℤ}

private theorem escape (S : Set G) (hs : S.Finite) {m : ℕ} (hm : 0 < m)
    {a : G} (ha : ¬ IsOfFinAddOrder a) :
    ∀ᶠ n : ℕ in atTop, (1+n*m) • a ∉ S := by
  let F (n : ℕ) := (1+n*m) • a
  have unequal : ∀ i j : ℕ, i < j → i • a ≠ j • a := by
    intro i j hij he
    apply ha
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨j-i,Nat.sub_pos_of_lt hij,?_⟩
    apply add_right_cancel (b := i • a)
    rw [← add_smul,Nat.sub_add_cancel hij.le,zero_add,he]
  have hi : Injective F := by
    intro i j hij
    apply Nat.eq_of_mul_eq_mul_right hm
    apply Nat.add_left_cancel (n := 1)
    exact le_antisymm (le_of_not_gt (fun h => unequal _ _ h hij.symm))
      (le_of_not_gt (fun h => unequal _ _ h hij))
  obtain ⟨b,hb⟩ := (hs.preimage hi.injOn).bddAbove
  filter_upwards [eventually_gt_atTop b] with n hn
  exact fun he => hn.not_ge (hb (show n ∈ F ⁻¹' S from he))

private theorem collisions (hf : (support f).Finite) {m : ℕ} (hm : 0 < m)
    (s : Finset I) (u : I → G) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ s, ∀ j ∈ s, ∀ x,
      f (x + (1+n*m) • (-u i)) ≠ 0 → f (x + (1+n*m) • (-u j)) ≠ 0 →
        IsOfFinAddOrder (u j - u i) := by
  refine (eventually_all_finite s.finite_toSet).mpr fun i _ => ?_
  refine (eventually_all_finite s.finite_toSet).mpr fun j _ => ?_
  by_cases he : IsOfFinAddOrder (u j - u i)
  · exact Eventually.of_forall fun _ _ _ _ => he
  filter_upwards [escape _ (hf.sub hf) hm he] with n hn x h₁ h₂
  exfalso
  apply hn
  have h := sub_mem_sub (show x + (1+n*m) • (-u i) ∈ support f from h₁)
    (show x + (1+n*m) • (-u j) ∈ support f from h₂)
  rwa [add_sub_add_left_eq_sub,← smul_sub,neg_sub_neg] at h

/-- Lemma B.1 (`lem:split`). For the class of index j, take c = u j.
The argument works for any integer weights, including signs. -/
theorem separation (s : Finset I) (u : I → G) (w : I → ℤ) (hf : (support f).Finite)
    (h : ∀ x, ∑ i ∈ s, w i * f (x - u i) = 0) (c : G) :
    ∀ x, ∑ i ∈ s.filter (fun i => IsOfFinAddOrder (u i - c)), w i * f (x - u i) = 0 := by
  obtain ⟨B,hB⟩ := (hf.image (fun x => (f x).natAbs)).bddAbove
  have hb : ∀ x, (f x).natAbs ≤ B := by
    intro x
    by_cases hx : f x = 0
    · simp [hx]
    exact hB (mem_image_of_mem _ (show x ∈ support f from hx))
  let v (i : I) := -u i
  let t := s.filter (fun i => IsOfFinAddOrder (u i - c))
  let m := (mass s w * B).factorial
  have full : act (mask ℤ s w v) f = 0 := by
    funext x
    simpa only [mask_apply,Pi.zero_apply,Int.cast_id,v,sub_eq_add_neg] using h x
  suffices part : act (mask ℤ t w v) f = 0 by
    intro x
    simpa only [mask_apply,Pi.zero_apply,Int.cast_id,v,t,sub_eq_add_neg] using congrFun part x
  apply undilate _ _ _ _ m
  filter_upwards [collisions hf (show 0 < m from Nat.factorial_pos _) s u] with n hn
  funext x
  by_contra hne
  rw [mask_apply,Pi.zero_apply] at hne
  obtain ⟨i,hi,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have eq := congrFun (progression hb full n) x
  rw [mask_apply,Pi.zero_apply] at eq
  apply hne
  refine Eq.trans (Finset.sum_subset (Finset.filter_subset _ s) ?_) eq
  intro j hj hj'
  by_cases hz : f (x+(1+n*m) • v j) = 0
  · exact mul_eq_zero_of_right _ hz
  obtain ⟨hi',hi''⟩ := Finset.mem_filter.mp hi
  have same := (hn i hi' j hj x (right_ne_zero_of_mul he) hz).add hi''
  rw [sub_add_sub_cancel] at same
  exact (hj' (Finset.mem_filter.mpr ⟨hj,same⟩)).elim

end PlanarTiling.Paper
