import PlanarTiling.FinalValues

/-! A finite palette and uniform local mass imply local finiteness,
by considering each nonzero coefficient separately. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
variable {J L : Finset ℝ} {Y : Type*} {g : Y → ℝ → ℝ}

theorem level_finite (h : Bound w R C) (ha : a ≠ 0) (x : ℝ) :
    {z ∈ closedBall x R | w z = a}.Finite := by
  by_contra hn
  have hi : {z ∈ closedBall x R | w z = a}.Infinite := hn
  have hp := abs_pos.mpr ha
  obtain ⟨n,hN⟩ := exists_nat_gt (C / |a|)
  obtain ⟨s,hs,he⟩ := hi.exists_subset_card_eq n
  have hb := h x s (fun i hi => (hs hi).1)
  have hh : ∑ i ∈ s, |w i| = ∑ _i ∈ s, |a| :=
    Finset.sum_congr rfl fun i hi => congrArg abs (hs hi).2
  rw [hh,Finset.sum_const,nsmul_eq_mul,he] at hb
  exact ((div_lt_iff₀ hp).mp hN).not_ge hb

theorem tame_finite_values (hv : (range w).Finite) (h : ∀ R, ∃ C, Bound w R C) :
    Tame w := by
  refine ⟨?_,h⟩
  intro W hW
  obtain ⟨R,hR⟩ := hW.subset_closedBall 0
  obtain ⟨C,hC⟩ := h R
  apply ((hv.diff (t := {0})).biUnion
    (fun a ha => level_finite hC (show a ≠ 0 from ha.2) 0)).subset
  intro z hz
  exact mem_biUnion (show w z ∈ range w \ {0} from ⟨mem_range_self _,hz.1⟩)
    (show z ∈ {z ∈ closedBall 0 R | w z = w z} from ⟨hR hz.2,rfl⟩)

theorem FinalValues.tame (h : FinalValues w a v) (ha : 0 < a) (hw : Tame w)
    (hs : Sparse (jump a w) a) : Tame v := by
  apply tame_finite_values (h.finite ha hw hs)
  intro R
  obtain ⟨C,hC⟩ := hw.2 R
  exact ⟨C,h.bound hC⟩

theorem FinalValues.jump (h : FinalValues w a v) (t : ℝ) :
    FinalValues (LineMass.jump t w) a (LineMass.jump t v) := by
  intro x
  filter_upwards [h x,h (x+t)] with n hn he
  simp only [LineMass.jump,hn,show ray x a n+t = ray (x+t) a n by rw [ray,ray,add_right_comm],he]

theorem FinalValues.steps (h : FinalValues w a v) (J : Finset ℝ) :
    FinalValues (LineMass.steps J w) a (LineMass.steps J v) := by
  induction J using Finset.induction_on with
  | empty => rwa [steps_empty,steps_empty]
  | @insert i s hi ih => rw [steps_insert hi,steps_insert hi]; exact ih.jump _

theorem final_zero (hk : steps J w = 0) (hv : ∀ a ∈ J, FinalValues w a 0) : w = 0 := by
  induction J using Finset.induction_on with
  | empty => rwa [steps_empty] at hk
  | @insert a s ha ih =>
    rw [steps_insert ha,jump_period] at hk
    refine ih ?_ (fun i hi => hv _ (Finset.mem_insert_of_mem hi))
    have he := (hv a (Finset.mem_insert_self _ _)).steps s
    rw [steps_zero] at he
    funext x
    obtain ⟨n,hn⟩ := (he x).exists
    exact (hk.nat_mul n x).symm.trans hn

end PlanarTiling.LineMass
