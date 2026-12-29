import PlanarTiling.Substitute

/-! Rearranging a locally finite signed sum. There is one uniform support
bound after substitution because the dictionary of masks is finite. -/
noncomputable section
namespace PlanarTiling.Shift
open AddMonoidAlgebra Set

theorem global_sum (p : Pol) (f : Config) (x : Plane) :
    act p f x = ∑ᶠ g, p g * f (x+g) := by
  rw [as_sum]
  symm
  apply finsum_eq_sum_of_support_subset
  intro g hg
  exact Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hg)

theorem recombine {I : Type*} (s : Finset I) (E : Finset Plane)
    (c : Plane → Plane → I) (hc : ∀ a e, e ∈ E → c a e ∈ s)
    (M : Config) (H : Pol) (V : I → Pol)
    (hL : ∀ a, ∑ e ∈ E, single 0 (M (a+e)) * V (c a e) = 0)
    (hR : ∀ b, M b ≠ 0 → ∑ e ∈ E, single e (1:ℤ) * V (c (b-e) e) = H) :
    act H M = 0 := by
  classical
  let S := s.biUnion fun i => (V i).support
  have hs (a e : Plane) (he : e ∈ E) (g : Plane) (hg : V (c a e) g ≠ 0) : g ∈ S :=
    Finset.mem_biUnion.mpr ⟨_,hc _ _ he,Finsupp.mem_support_iff.mpr hg⟩
  funext x
  let f := fun g e => V (c (x+g) e) g * M (x+g+e)
  let q := fun u e => V (c (x+u-e) e) (u-e) * M (x+u)
  have hf (e) (he : e ∈ E) : (Function.support fun g => f g e).Finite :=
    S.finite_toSet.subset fun g hg => hs _ _ he _ (left_ne_zero_of_mul hg)
  have hq (e) (he : e ∈ E) : (Function.support fun u => q u e).Finite := by
    apply (S.finite_toSet.image (fun g => g+e)).subset
    intro u hu
    exact ⟨u-e,hs (x+u-e) e he _ (left_ne_zero_of_mul hu),sub_add_cancel u e⟩
  have hr (u : Plane) : H u * M (x+u) = ∑ e ∈ E, q u e := by
    by_cases h : M (x+u) = 0
    · simp [q,h]
    rw [← hR _ h,Corner.at_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [single_mul_apply,one_mul,show -e+u = u-e by abel]
  have hl (g : Plane) : ∑ e ∈ E, f g e = 0 := by
    have ha := congrArg (fun p : Pol => p g) (hL (x+g))
    change (∑ e ∈ E, single 0 (M (x+g+e)) * V (c (x+g) e) : Pol) g = (0:ℤ) at ha
    rw [Corner.at_sum] at ha
    rw [← ha]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [single_mul_apply,neg_zero,zero_add,mul_comm]
  have hshift (e : Plane) : ∑ᶠ u, q u e = ∑ᶠ g, f g e := by
    apply finsum_eq_of_bijective _ (Equiv.subRight e).bijective
    intro u
    change _ = f (u-e) e
    simp only [f,q,← add_sub_assoc,sub_add_cancel]
  rw [global_sum,finsum_congr hr,finsum_sum_comm E q hq]
  simp only [hshift]
  rw [← finsum_sum_comm E f hf]
  exact finsum_eq_zero_of_forall_eq_zero hl

end PlanarTiling.Shift
