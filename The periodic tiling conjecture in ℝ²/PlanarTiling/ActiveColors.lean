import PlanarTiling.IntervalGroups

/-! A colour is active if it appears alone on a positive-measure
part of the interval. Two active colours cannot be in different
groups once every group has constant total. -/
noncomputable section
namespace PlanarTiling.Shift
open Set MeasureTheory Filter Function
variable {I J : Type*} {F : I → ℝ → ℤ} {W : Set ℝ}

def Active (F : I → ℝ → ℤ) (W : Set ℝ) (i : I) : Prop :=
  ∃ᵐ x ∂volume, x ∈ W ∧ F i x = 1 ∧ ∀ j, j ≠ i → F j x = 0

theorem Active.same [Fintype I] [DecidableEq J] {i j : I}
    (hi : Active F W i) (hj : Active F W j) (g : I → J)
    (h : ConstantOn volume W (groupTotal F g (g i))) : g i = g j := by
  classical
  obtain ⟨c,hc⟩ := h
  obtain ⟨x,⟨hx,hx',hs⟩,he⟩ := (hi.and_eventually hc).exists
  obtain ⟨y,⟨hy,_,ht⟩,hf⟩ := (hj.and_eventually hc).exists
  have h1 : groupTotal F g (g i) x = 1 := by
    unfold groupTotal
    rw [Finset.sum_eq_single_of_mem i (by simp),hx']
    exact fun k _ hk => hs k hk
  by_contra hn
  have h0 : groupTotal F g (g i) y = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    exact ht k (fun e => hn ((Finset.mem_filter.mp hk).2.symm.trans (congrArg g e)))
  exact one_ne_zero (h1.symm.trans ((he hx).trans ((hf hy).symm.trans h0)))

variable {X : Type*} [Fintype I] {l : Filter X} [l.NeBot]

theorem active_together [Fintype J] [DecidableEq J]
    (hw : IsOpen W) (ht : IsPreconnected W) (hm : ∀ i, Measurable (F i))
    {B : ℕ} (hb : ∀ i x, (F i x).natAbs ≤ B)
    {h : X → I → ℝ} (c : X → ℤ)
    (hs : ∀ᶠ n in l, ∀ᵐ x ∂volume, x ∈ W → ∑ i, F i (x+h n i) = c n)
    {g : I → J} {w : X → J → ℝ}
    (he : ∀ᶠ n in l, ∀ i, w n (g i) = h n i)
    (hlim : ∀ j, Tendsto (fun n => w n j) l (nhds 0))
    (hInj : ∀ᶠ n in l, Injective (w n))
    {i j : I} (hi : Active F W i) (hj : Active F W j) : g i = g j := by
  apply hi.same hj g
  have hm' (k) : Measurable (groupTotal F g k) :=
    Finset.measurable_sum _ (fun i _ => hm i)
  apply separate_interval hw ht hm' (groupTotal_bound hb g) hlim hInj c _ (g i)
  filter_upwards [hs,he] with n hn hn'
  filter_upwards [hn] with x hx hx'
  rw [groupTotal_sum F g _ _ hn',hx hx']

end PlanarTiling.Shift
