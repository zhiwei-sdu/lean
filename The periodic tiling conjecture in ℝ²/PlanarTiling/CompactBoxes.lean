import PlanarTiling.CompactArea

/-! # A family of 420 nonempty rectangles

We replace the two entries at index zero with the merged rectangle
and the displaced top rectangle at N. This keeps the index count
unchanged. No minimality of this count is asserted.
-/
noncomputable section
namespace PlanarTiling.CompactMasks
open Set

structure Box where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  valid : a < b ∧ c < d ∧ Quadratic a ∧ Quadratic b ∧ Quadratic c ∧ Quadratic d

def Box.region (B : Box) : Region := Ico B.a B.b ×ˢ Ico B.c B.d

private theorem width (t : Bool) (n : ℕ) : leftX t n < rightX t n := by
  cases t <;> simp [leftX,rightX,alpha_range.1,alpha_range.2]

private theorem scaled (n : ℕ) : Quadratic ((n:ℝ)/D) := by
  simpa using Quadratic.rat ((n:ℚ)/D)

private theorem scaled_alpha : Quadratic (alpha / D) := by
  refine ⟨0,1 / (2 * (D:ℚ)),?_⟩
  unfold alpha
  push_cast
  ring

private theorem shifted (n : ℕ) : Quadratic (shift n) := by
  refine ⟨0,(baseIndex n:ℚ) / (8 * (k:ℚ) * D),?_⟩
  unfold shift alpha
  push_cast
  ring

def ordinary (t : Bool) (n : ℕ) : Box where
  a := leftX t n
  b := rightX t n
  c := lo t n
  d := hi t n
  valid := by
    refine ⟨width t n,?_,(q_x t n).1,(q_x t n).2,?_⟩
    · unfold lo hi
      split
      · exact div_lt_div_of_pos_right alpha_range.2 positive_D
      exact add_lt_add_right (div_lt_div_of_pos_right (lt_add_one _) positive_D) _
    unfold lo hi
    split
    · exact ⟨scaled_alpha,by simpa using scaled 1⟩
    exact ⟨(scaled _).add (shifted _),by
      simpa using (scaled (cellIndex t n + 1)).add (shifted n)⟩

def merged : Box where
  a := 0
  b := 1
  c := lo false 0
  d := hi false 0
  valid := by
    have h := (ordinary false 0).valid
    exact ⟨zero_lt_one,h.2.1,by simpa using Quadratic.nat 0,
      by simpa using Quadratic.nat 1,h.2.2.2.2⟩

def displaced : Box where
  a := leftX true N
  b := rightX true N
  c := cutLo
  d := cutHi
  valid := by
    have hl : Quadratic cutLo := by simpa [cutLo] using scaled (k+1)
    refine ⟨width true N,div_lt_div_of_pos_right
      (lt_add_of_pos_right _ alpha_range.1) positive_D,
      (q_x true N).1,(q_x true N).2,hl,?_⟩
    rw [cutHi,add_div]
    exact hl.add scaled_alpha

theorem edge_indices : 0 ∈ S₀ ∧ 0 ∈ S₁ ∧ N ∈ S₁ ∧ N ∉ S₀ := by
  refine ⟨(mem₀ _).mpr ⟨0,by unfold Base₀; decide,0,Or.inl rfl,rfl⟩,
    (mem₁ _).mpr ⟨0,by unfold Base₁; decide,0,Or.inl rfl,rfl⟩,
    (mem₁ _).mpr ⟨0,by unfold Base₁; decide,2,Or.inr rfl,rfl⟩,?_⟩
  intro h
  obtain ⟨b,hb,d,hd,he⟩ := (mem₀ _).mp h
  have hn := hb.1
  unfold column N k at *
  split_ifs at he <;> omega

theorem zero_merged : merged.region = slab false 0 ∪ slab true 0 := by
  have h : vertical true 0 = vertical false 0 := by rfl
  have he : vertical false 0 = Ico (lo false 0) (hi false 0) := by
    simp only [vertical,if_neg (show 0 ≠ N by decide),union_empty]
  ext x
  rw [slab,slab,h,he]
  simp only [Box.region,merged,mem_prod,mem_Ico,leftX,rightX,mem_union,
    Bool.false_eq_true,if_true,if_false,Nat.cast_zero,zero_add]
  have ha := alpha_range
  rcases le_or_gt alpha x.1 with h'|h' <;> constructor
  · intro hx
    exact Or.inr ⟨⟨h',hx.1.2⟩,hx.2⟩
  · rintro (hx|hx) <;> exact ⟨⟨by linarith [hx.1.1],by linarith [hx.1.2]⟩,hx.2⟩
  · intro hx
    exact Or.inl ⟨⟨hx.1.1,h'⟩,hx.2⟩
  rintro (hx|hx) <;> exact ⟨⟨by linarith [hx.1.1],by linarith [hx.1.2]⟩,hx.2⟩

theorem right_split : slab true N = (ordinary true N).region ∪ displaced.region := by
  simp only [slab,vertical,if_true,prod_union,Box.region,ordinary,displaced]

theorem unchanged (t : Bool) {n : ℕ} (hn : n ≠ N) : slab t n = (ordinary t n).region := by
  simp only [slab,vertical,if_neg hn,union_empty,Box.region,ordinary]

end PlanarTiling.CompactMasks
