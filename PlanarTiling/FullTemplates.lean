import PlanarTiling.Sharp
import PlanarTiling.Area
import PlanarTiling.Columns

/-! The two uncut templates in (2.2), with their actual half-open boundaries. -/
noncomputable section
namespace PlanarTiling
open Set MeasureTheory Masks Function Mixed Cycle Corner Filter Topology
open scoped Pointwise
variable {Λ : Region} {x y : ℝ} {p q u v : Plane}

def sectionBand (t : Bool) (n : ℕ) := piece t n false ∪ piece t n true
def wholeSlab (t : Bool) (n : ℕ) : Region :=
  Ico (n : ℝ) (n + 1) ×ˢ sectionBand t n

def template (t : Bool) : Region := ⋃ n ∈ (cols t).toFinset, wholeSlab t n

theorem sectionBand_iff (t : Bool) (n : ℕ) (y : ℝ) :
    y ∈ sectionBand t n ↔ y - height t ∈ sectionSet t n := by
  simp only [sectionBand,piece,sectionSet,mem_union,mem_Ico,bottom,topY,
    Bool.false_eq_true,if_true,if_false]
  simp only [le_sub_iff_add_le,sub_lt_iff_lt_add,add_assoc,add_comm]

theorem template_mem (t : Bool) (p : Plane) :
    p ∈ template t ↔ ∃ n : Col t, p.1 - n.val ∈ Ico (0:ℝ) 1 ∧ p.2 ∈ sectionBand t n.val := by
  simp only [template,mem_iUnion,wholeSlab,mem_prod,mem_Ico,exists_prop,Subtype.exists,
    Col,le_sub_iff_add_le,sub_lt_iff_lt_add,zero_add,add_comm (1:ℝ)]

theorem template_rectangles (t : Bool) : RectangleUnion (template t) := by
  apply rectangle_union_of_family (ι := Col t × Bool) (template t)
    (fun i => i.1.val) (fun i => (i.1.val:ℝ)+1)
    (fun i => bottom t i.1.val i.2) (fun i => topY t i.1.val i.2)
  · rintro ⟨n,j⟩
    exact ⟨Quadratic.nat n.val, by simpa using Quadratic.nat (n.val + 1), q_y t n.val j⟩
  · intro p
    rw [template_mem]
    simp only [Prod.exists, Bool.exists_bool, sectionBand, piece, mem_union,mem_Ico,
      le_sub_iff_add_le,sub_lt_iff_lt_add,zero_add,add_comm (1:ℝ),and_or_left]

theorem template_area (t : Bool) : volume (template t) = 1 / 105 := by
  have hpair : ((cols t).toFinset : Set ℕ).PairwiseDisjoint (wholeSlab t) := by
    rw [Set.pairwiseDisjoint_iff]
    rintro n _ m _ ⟨a,⟨ha,_⟩,hb,_⟩
    rcases lt_trichotomy n m with h|h|h
    · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
      exact False.elim ((not_lt_of_ge (this.trans hb.1)) ha.2)
    · exact h
    · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      exact False.elim ((not_lt_of_ge (this.trans ha.1)) hb.2)
  have hc : (cols t).toFinset.card = 22050 := by
    simpa only [Col,Fintype.card_coe] using cardCol t
  have hv (n : ℕ) (hn : n ∈ (cols t).toFinset) :
      volume (wholeSlab t n) = ENNReal.ofReal (1/(D:ℝ)) := by
    rw [wholeSlab,Measure.volume_eq_prod,Measure.prod_prod,sectionBand,
      vertical_length t n (col_le (List.mem_toFinset.mp hn)),Real.volume_Ico]
    simp
  rw [template,measure_biUnion_finset hpair (fun _ _ =>
    measurableSet_Ico.prod (measurableSet_Ico.union measurableSet_Ico)),
    Finset.sum_congr rfl hv,Finset.sum_const,hc,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  rw [show ((22050:ℕ) : ℝ) * (1/(D:ℝ)) = 1/105 by rw [parameters.2.2.2]; norm_num]
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

theorem template_admissible (t : Bool) : Admissible (template t) := by
  refine ⟨?_, ?_, ?_⟩
  · apply (Bornology.isBounded_biUnion (cols t).toFinset.finite_toSet).mpr
    intro n _
    have b : ∀ a b : ℝ, Bornology.IsBounded (Ico a b) :=
      fun _ _ => isCompact_Icc.isBounded.subset Ico_subset_Icc_self
    exact (b _ _).prod ((b _ _).union (b _ _))
  · apply MeasurableSet.nullMeasurableSet
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      measurableSet_Ico.prod (measurableSet_Ico.union measurableSet_Ico)
  · rw [template_area]; norm_num

theorem lemma41 (hc : Covers starTile Λ) (hf : Full Λ) {h : ℝ}
    (hh : 0 < h) (hp : Period Λ (0,h)) : ∃ m : ℤ, (D:ℝ)*h = 6*m := by
  obtain ⟨_,he,m,rfl⟩ := level_of_orbit (orbits_of_full hc hf) hh hp
  exact ⟨m,by rw [← he]; push_cast; rfl⟩

theorem lemma42 (hc : Covers starTile Λ) (hf : Full Λ) :
    Period Λ (0,(k:ℝ)/D) ∨ Period Λ (0,((k:ℝ)+1)/D) := by
  obtain ⟨h,_,hp,he⟩ := forbidden_period (edges_of_full hc hf)
  rcases he with he|he
  · left; rw [← he,mul_div_cancel_left₀ _ D_pos.ne']; assumption
  · right; rw [← he,mul_div_cancel_left₀ _ D_pos.ne']; assumption

end PlanarTiling
