import PlanarTiling.TransverseStep

/-! From a sampled real filling back to a genuine binary solution,
with two exact periods in a prescribed group. -/
noncomputable section
namespace PlanarTiling.Average
open Set Function Shift

theorem real_bit_lamp {b : Weight} (hb : ∀ x, Bit (b x)) :
    realOf (lamp (support b)) = b := by
  funext x
  unfold realOf
  rcases hb x with h|h
  · rw [lamp_off (notMem_support.mpr h),Int.cast_zero,h]
  · rw [lamp_on (mem_support.mpr (show b x ≠ 0 by rw [h]; exact one_ne_zero)),Int.cast_one,h]

theorem lamp_period_of_real {b : Weight} {d : Plane} (hd : Periodic b d) :
    Invariant (lamp (support b)) d := by
  intro x
  simp only [lamp,mem_support,hd x]

theorem det_nsmul {u v : Plane} (hd : det u v ≠ 0) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    det (a • u) (b • v) ≠ 0 := by
  have h : areaMap v u ≠ 0 := by
    rw [area_flip]
    exact neg_ne_zero.mpr hd
  have h' := area_nsmul_ne h ha
  rw [area_flip] at h'
  exact area_nsmul_ne (neg_ne_zero.mp h') hb

variable {C : Board} {s : Finset Plane} {v : Plane → Plane} {d u w : Plane}
    {b : Weight} {H : Plane → Weight} {L : AddSubgroup Plane}

theorem Filling.to_binary (F : Filling C s v d b H) (hn : C.E.Nonempty)
    (hv : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → det (v i) (v j) ≠ 0)
    (hu : u ∈ C.allowed) (hw : w ∈ C.allowed) (hd : det u w ≠ 0) (h1 : u ∈ L) (h2 : w ∈ L) :
    ∃ A : Config, Binary A ∧ support A ⊆ C.E ∧ conv (lamp C.Ω) A = C.G ∧ FullIn L A := by
  obtain ⟨b',H',Q,hq⟩ := F.process (Finset.Subset.refl _)
  let g := filled s v d b' H'
  obtain ⟨a,ha,he⟩ := Q.period_multiple hn hv hu
  obtain ⟨c,hc,hf⟩ := Q.period_multiple hn hv hw
  have hs : support (lamp (support g)) ⊆ C.E := by rw [lamp_support]; exact Q.filled_sites
  refine ⟨_,lamp_binary _,hs,?_,_,L.nsmul_mem h1 a,_,L.nsmul_mem h2 c,
    det_nsmul hd ha hc,lamp_period_of_real he,lamp_period_of_real hf⟩
  funext x
  rw [Board.conv_sites hs]
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sum]
  change ∑ y ∈ C.sites x, realOf (lamp (support g)) y = _
  rw [real_bit_lamp (Q.filled_binary hq)]
  exact Q.filled_sum x

theorem Board.periodize {B : Config} (hn : C.E.Nonempty)
    (hb : Binary B) (hs : support B ⊆ C.E) (he : conv (lamp C.Ω) B = C.G)
    (hz : Shift.piece B s v = 0) (ha : ∀ i ∈ s, v i ∈ C.allowed)
    (hnz : ∀ i ∈ s, v i ≠ 0)
    (hv : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → det (v i) (v j) ≠ 0)
    (hu : u ∈ C.allowed) (hw : w ∈ C.allowed) (hd : det u w ≠ 0) (h1 : u ∈ L) (h2 : w ∈ L) :
    ∃ A : Config, Binary A ∧ support A ⊆ C.E ∧ conv (lamp C.Ω) A = C.G ∧ FullIn L A := by
  obtain ⟨r,hr,hsh,ht⟩ := Board.transverse hn ha hv hu hw hd hnz
  let P : Pattern C := ⟨B,s,v,r,hb,hs,he,hz,ha,hr,hsh,ht,hv⟩
  obtain ⟨_,_,F⟩ := P.filling
  exact F.to_binary hn hv hu hw hd h1 h2

end PlanarTiling.Average
