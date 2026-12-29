import PlanarTiling.CompactBoxes

/-! # The 420-rectangle presentation of the region in Section 2 -/
noncomputable section
namespace PlanarTiling.CompactMasks
open Set MeasureTheory

abbrev BoxIndex := ↥S₀.toFinset ⊕ ↥S₁.toFinset

def boxAt : BoxIndex → Box
  | .inl i => if i.val = 0 then merged else ordinary false i.val
  | .inr i => if i.val = 0 then displaced else ordinary true i.val

theorem index_count : Fintype.card BoxIndex = 420 := by
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,
    List.toFinset_card_of_nodup both_nodup.1,List.toFinset_card_of_nodup both_nodup.2,
    counts.1,counts.2]

theorem box_union : paperTile = ⋃ i, (boxAt i).region := by
  obtain ⟨h₀,h₁,hN,hN'⟩ := edge_indices
  have hz : N ≠ 0 := by decide
  ext x
  have merged_mem (h : x ∈ slab false 0 ∪ slab true 0) : ∃ i, x ∈ (boxAt i).region := by
    refine ⟨.inl ⟨0,List.mem_toFinset.mpr h₀⟩,?_⟩
    simpa only [boxAt,if_true,zero_merged] using h
  rw [paperTile,mem_union,mem_iUnion]
  simp only [stripFamily,mem_iUnion,indices,Bool.false_eq_true,if_false,if_true,
    List.mem_toFinset]
  constructor
  · rintro (⟨n,hn,hx⟩|⟨n,hn,hx⟩)
    · by_cases h : n = 0
      · subst n
        exact merged_mem (Or.inl hx)
      refine ⟨.inl ⟨n,List.mem_toFinset.mpr hn⟩,?_⟩
      have ne : n ≠ N := by rintro rfl; contradiction
      simpa only [boxAt,if_neg h,← unchanged false ne] using hx
    by_cases h : n = 0
    · subst n
      exact merged_mem (Or.inr hx)
    by_cases h' : n = N
    · subst n
      rw [right_split] at hx
      rcases hx with hy|hy
      · exact ⟨.inr ⟨N,List.mem_toFinset.mpr hn⟩,by simpa only [boxAt,if_neg hz] using hy⟩
      exact ⟨.inr ⟨0,List.mem_toFinset.mpr h₁⟩,hy⟩
    exact ⟨.inr ⟨n,List.mem_toFinset.mpr hn⟩,by
      simpa only [boxAt,if_neg h,← unchanged true h'] using hx⟩
  rintro ⟨(⟨n,hn⟩|⟨n,hn⟩),hx⟩
  · have h := List.mem_toFinset.mp hn
    by_cases h' : n = 0
    · subst n
      change x ∈ merged.region at hx
      rw [zero_merged] at hx
      exact hx.imp (fun a => ⟨0,h₀,a⟩) (fun a => ⟨0,h₁,a⟩)
    have ne : n ≠ N := by rintro rfl; contradiction
    exact Or.inl ⟨n,h,by simpa only [boxAt,if_neg h',← unchanged false ne] using hx⟩
  have h := List.mem_toFinset.mp hn
  by_cases h' : n = 0
  · subst n
    exact Or.inr ⟨N,hN,by rw [right_split]; exact Or.inr hx⟩
  refine Or.inr ⟨n,h,?_⟩
  simp only [boxAt,if_neg h'] at hx
  by_cases he : n = N
  · subst n
    rw [right_split]
    exact Or.inl hx
  rwa [unchanged true he]

/-- Exactly 420 entries, each with positive width and height and
vertices in ℚ(√2). This concerns the specified region, not starTile. -/
theorem rectangles420 : ∃ B : Fin 420 → Box, paperTile = ⋃ i, (B i).region := by
  let e := Fintype.equivFinOfCardEq index_count
  refine ⟨fun i => boxAt (e.symm i),?_⟩
  rw [box_union]
  exact (e.symm.surjective.iUnion_comp (fun i => (boxAt i).region)).symm

theorem geometry : RectangleUnion paperTile ∧ Admissible paperTile ∧
    volume paperTile = 1/105 := by
  obtain ⟨B,hB⟩ := rectangles420
  exact ⟨⟨420,fun i => (B i).a,fun i => (B i).b,fun i => (B i).c,fun i => (B i).d,
    fun i => (B i).valid,hB⟩,paper_admissible,paper_area⟩

end PlanarTiling.CompactMasks
