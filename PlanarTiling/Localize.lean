import PlanarTiling.Ownership

/-! The local and global identities of the signed version of Lemma 9.1.
The zero convolution is pointwise in this module. -/
noncomputable section
namespace PlanarTiling.Shift
open AddMonoidAlgebra Set Function

def conv (F M : Config) (x : Plane) : ℤ := ∑ᶠ a : Plane, M a * F (x-a)

namespace Window
variable {F M : Config} (W : Window F M)

theorem restrict_cell (h : conv F M = 0) (a x : Plane) :
    ∑ e ∈ W.E, act (single 0 (M (a+e))) (W.part (W.patch a,e)) x = 0 := by
  classical
  simp only [act_single,add_zero,part]
  by_cases hc : W.cellOf (W.patch a) x
  · simp only [if_pos hc]
    have ho : W.owns (x+a) a := (W.cell_iff _ _).mp (by rwa [add_sub_cancel_right])
    have hs : Function.support (fun e => M (a+e) * F (x-e)) ⊆ (W.E : Region) := by
      intro e he
      have h1 : M (a+e) ≠ 0 := left_ne_zero_of_mul he
      have h2 : F (x-e) ≠ 0 := right_ne_zero_of_mul he
      have h3 : F (x+a-(a+e)) ≠ 0 := by rwa [show x+a-(a+e) = x-e by abel]
      simpa only [add_sub_cancel_left] using W.cuts ho.1.1 h1 ho.1.2 h3
    rw [← finsum_eq_sum_of_support_subset _ hs]
    have eq : conv F M (x+a) = 0 := congrFun h _
    rw [← eq]
    apply finsum_eq_of_bijective _ (Equiv.addLeft a).bijective
    intro e
    change _ = M (a+e) * F (x+a-(a+e))
    rw [show x+a-(a+e) = x-e by abel]
  · simp only [if_neg hc,mul_zero,Finset.sum_const_zero]

open Classical in
theorem value_part (b e x : Plane) :
    act (single e 1) (W.part (W.patch (b-e),e)) x =
      if W.owns (x+b) (b-e) then F x else 0 := by
  classical
  have he : W.cellOf (W.patch (b-e)) (x+e) ↔ W.owns (x+b) (b-e) := by
    simpa only [show x+b-(b-e) = x+e by abel] using W.cell_iff (x+b) (b-e)
  simp only [act_single,one_mul,part,he,add_sub_cancel_right]

theorem recover (b : Plane) (hb : M b ≠ 0) (x : Plane) :
    ∑ e ∈ W.E, act (single e 1) (W.part (W.patch (b-e),e)) x = F x := by
  classical
  simp only [value_part]
  by_cases hx : F x = 0
  · simp [hx]
  have h : hit F M (x+b) b := ⟨hb,by rwa [add_sub_cancel_right]⟩
  obtain ⟨a,ha,hu⟩ := W.owner _ _ h
  have he := W.cuts ha.1.1 h.1 ha.1.2 h.2
  rw [Finset.sum_eq_single_of_mem (b-a) he]
  · rw [sub_sub_cancel,if_pos ha]
  intro e _ hne
  apply if_neg
  intro ho
  have eq : b-e = a := hu _ ho
  exact hne (by rw [← eq,sub_sub_cancel])

include W in
theorem annihilating_mask (hb : Bornology.IsBounded (support F)) (hf : F ≠ 0)
    (h : conv F M = 0) : ∃ H : Pol, H ≠ 0 ∧ act H M = 0 := by
  classical
  obtain ⟨H,V,hn,hp⟩ := replacement hb hf W.part (W.E.powerset ×ˢ W.E)
  refine ⟨H,hn,recombine _ W.E (fun a e => (W.patch a,e)) W.patch_in M H V ?_ ?_⟩
  · intro a
    exact hp.zero_sum W.E (fun e => (W.patch a,e)) (W.patch_in a)
      (fun e => single 0 (M (a+e))) (W.restrict_cell h a)
  · intro b hb'
    exact hp.total W.E (fun e => (W.patch (b-e),e)) (fun e he => W.patch_in _ _ he)
      (fun e => single e 1) (W.recover b hb')

end Window

theorem localization {F M : Config} (hb : Bornology.IsBounded (support F)) (hf : F ≠ 0)
    (hl : FLC (support M)) (h : conv F M = 0) :
    ∃ H : Pol, H ≠ 0 ∧ act H M = 0 := by
  obtain ⟨W⟩ := make_window hb hl
  exact W.annihilating_mask hb hf h

end PlanarTiling.Shift
