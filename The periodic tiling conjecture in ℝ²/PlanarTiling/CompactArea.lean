import PlanarTiling.CompactGeometry

/-! The area, boundedness and Borel measurability of the actual example. -/

noncomputable section
open MeasureTheory Set
namespace PlanarTiling.CompactMasks

theorem family_vol (t : Bool) :
    volume (stripFamily t) = ENNReal.ofReal
      (210 * ((if t then 1 - alpha else alpha) * (1/(D:ℝ)))) := by
  have hpair : ((indices t).toFinset : Set ℕ).PairwiseDisjoint (slab t) := by
    rw [Set.pairwiseDisjoint_iff]
    rintro n _ m _ ⟨x, ha, hb⟩
    exact (slab_unique ha hb).1
  have hc : (indices t).toFinset.card = 210 := by
    cases t
    · exact (List.toFinset_card_of_nodup both_nodup.1).trans counts.1
    · exact (List.toFinset_card_of_nodup both_nodup.2).trans counts.2
  rw [stripFamily, measure_biUnion_finset hpair (fun n _ => slab_meas t n),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 210)]
  let z := ENNReal.ofReal ((if t then 1-alpha else alpha) * (1/(D:ℝ)))
  calc
    _ = ∑ _n ∈ (indices t).toFinset, z := Finset.sum_congr rfl (fun n _ => slab_volume t n)
    _ = _ := by rw [Finset.sum_const, hc, nsmul_eq_mul]; norm_num [z]

theorem family_meas (t : Bool) : MeasurableSet (stripFamily t) :=
  MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => slab_meas t n

theorem family_bdd (t : Bool) : Bornology.IsBounded (stripFamily t) := by
  apply (Bornology.isBounded_biUnion (indices t).toFinset.finite_toSet).mpr
  intro n _
  have b : ∀ a b : ℝ, Bornology.IsBounded (Ico a b) :=
    fun _ _ => isCompact_Icc.isBounded.subset Ico_subset_Icc_self
  apply (b _ _).prod
  apply (b _ _).union
  split
  · exact b _ _
  exact Bornology.isBounded_empty

theorem paper_area : volume paperTile = 1 / 105 := by
  have hd : Disjoint (stripFamily false) (stripFamily true) := by
    apply disjoint_left.mpr
    intro x hx hy
    simp only [stripFamily, mem_iUnion] at hx hy
    obtain ⟨i,_,hi⟩ := hx
    obtain ⟨j,_,hj⟩ := hy
    exact Bool.false_ne_true (slab_unique hi hj).2
  rw [paperTile, measure_union hd (family_meas true), family_vol, family_vol]
  simp only [Bool.false_eq_true, if_false, if_true]
  have a := alpha_range
  have ap := a.1
  have d := positive_D
  have b : 0 ≤ 1-alpha := by linarith
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [show 210 * (alpha * (1/(D:ℝ))) + 210 * ((1-alpha) * (1/(D:ℝ))) =
      1/105 by rw [parameters.2.2]; push_cast; ring]
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

theorem paper_admissible : Admissible paperTile := by
  refine ⟨?_, ?_, ?_⟩
  · rw [paperTile]; exact (family_bdd false).union (family_bdd true)
  · rw [paperTile]; exact ((family_meas false).union (family_meas true)).nullMeasurableSet
  · rw [paper_area]; norm_num

end PlanarTiling.CompactMasks
