import PlanarTiling.Backward
import PlanarTiling.Extreme
import PlanarTiling.Cut

/-! Label separation with an infinite configuration and a finite
integer annihilator. Only finitely many values of the label occur
on the configuration, though each fiber may be infinite. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function Filter Corner
open scoped Pointwise
variable {G : Type} [AddCommGroup G] {f : G → ℤ} {p : RingOf ℤ G}
    {q : G →+ ℝ} {m : ℕ}

theorem escape_finite {S : Set ℝ} (hs : S.Finite) (hm : 0 < m) {a : ℝ} (ha : a ≠ 0) :
    ∀ᶠ n : ℕ in atTop, (1+n*m) • a ∉ S := by
  let F (n : ℕ) := (1+n*m) • a
  have hi : Injective F := by
    intro n k h
    unfold F at h
    rw [nsmul_eq_mul,nsmul_eq_mul] at h
    have e : 1+n*m = 1+k*m := by exact_mod_cast (mul_right_cancel₀ ha h)
    exact Nat.eq_of_mul_eq_mul_right hm (Nat.add_left_cancel e)
  obtain ⟨b,hb⟩ := (hs.preimage hi.injOn).bddAbove
  filter_upwards [eventually_gt_atTop b] with n hn
  exact fun he => hn.not_ge (hb (show n ∈ F ⁻¹' S from he))

theorem separate_support (hq : (q '' support f).Finite) (hm : 0 < m) (s : Finset G) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ s, ∀ j ∈ s, ∀ x,
      f (x+(1+n*m) • i) ≠ 0 → f (x+(1+n*m) • j) ≠ 0 → q i = q j := by
  refine (eventually_all_finite s.finite_toSet).mpr fun i _ => ?_
  refine (eventually_all_finite s.finite_toSet).mpr fun j _ => ?_
  by_cases he : q i = q j
  · exact Eventually.of_forall fun _ _ _ _ => he
  filter_upwards [escape_finite (hq.sub hq) hm (sub_ne_zero.mpr he)] with n hn x h1 h2
  exfalso
  apply hn
  have h := sub_mem_sub (mem_image_of_mem q (show x+(1+n*m) • i ∈ support f from h1))
    (mem_image_of_mem q (show x+(1+n*m) • j ∈ support f from h2))
  rwa [map_add,map_add,map_nsmul,map_nsmul,add_sub_add_left_eq_sub,← smul_sub] at h

theorem separated_mask (hq : (q '' support f).Finite) {B : ℕ}
    (hb : ∀ x, (f x).natAbs ≤ B) (hp : act p f = 0) (c : ℝ) :
    act (mask ℤ (p.support.filter (fun i => q i = c)) (fun i => p i) id) f = 0 := by
  let s := p.support.filter (fun i => q i = c)
  let m := (mass p.support (fun i => p i)*B).factorial
  have h : act (mask ℤ p.support (fun i => p i) id) f = 0 := by rwa [as_mask]
  apply undilate _ _ _ _ m
  filter_upwards [separate_support hq (show 0 < m from Nat.factorial_pos _) p.support]
    with n hn
  funext x
  by_contra hne
  rw [mask_apply,Pi.zero_apply] at hne
  obtain ⟨i,hi,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have e := congrFun (progression hb h n) x
  rw [mask_apply,Pi.zero_apply] at e
  apply hne
  refine Eq.trans (Finset.sum_subset (Finset.filter_subset _ p.support) ?_) e
  intro j hj hj'
  by_cases hz : f (x+(1+n*m) • j) = 0
  · change (↑(p j) : ℤ) * f (x+(1+n*m) • j) = 0
    rw [hz,mul_zero]
  obtain ⟨hi',eq⟩ := Finset.mem_filter.mp hi
  exact (hj' (Finset.mem_filter.mpr ⟨hj,(hn i hi' j hj x (right_ne_zero_of_mul he) hz).symm.trans eq⟩)).elim

theorem separate_config (hq : (q '' support f).Finite) {B : ℕ}
    (hb : ∀ x, (f x).natAbs ≤ B) (hp : act p f = 0) (c : ℝ) :
    act (phase q c p) f = 0 := by
  have eq : phase q c p = mask ℤ (p.support.filter (fun i => q i = c)) (fun i => p i) id := by
    have ht : (phase q c p).support = p.support.filter (fun i => q i = c) := by
      ext x
      change x ∈ (part q p c).support ↔ _
      rw [Finsupp.mem_support_iff,part_at,Finset.mem_filter,Finsupp.mem_support_iff]
      by_cases h : q x = c <;> simp [h]
    conv_lhs => rw [← as_mask (phase q c p),ht]
    unfold mask
    apply Finset.sum_congr rfl
    intro i hi
    have he : phase q c p i = p i := by
      change part q p c i = p i
      rw [part_at,if_pos (Finset.mem_filter.mp hi).2]
    simp only [he]
  rw [eq]
  exact separated_mask hq hb hp c

end PlanarTiling.Shift
