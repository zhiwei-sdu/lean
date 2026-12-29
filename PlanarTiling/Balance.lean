import PlanarTiling.Mixed

/-! From a tiling to a pointwise signed corner equation. The finite window
includes possible corner centers even for zero-area rectangles. -/

noncomputable section
namespace PlanarTiling.Mixed
open Set Filter
open scoped Topology Pointwise

variable {ι : Type} [Fintype ι] {Ω Λ : Region}

theorem balance (ha : Admissible Ω) (hr : RectangleUnion Ω) (hc : Covers Ω Λ)
    (a b c d : ι → ℝ) (hx : ∀ i, a i ≤ b i) (hy : ∀ i, c i ≤ d i)
    (ht : ∀ y : Plane, (∑ i, bit (y ∈ box (a i) (b i) (c i) (d i))) = bit (y ∈ Ω))
    (x : Plane) : (∑ i, corners (fun v => bit (v ∈ Λ)) x (a i) (b i) (c i) (d i)) = 0 := by
  classical
  let W := Icc (x.1-1) x.1 ×ˢ Icc (x.2-1) x.2
  have hw : Bornology.IsBounded W :=
    isCompact_Icc.isBounded.prod isCompact_Icc.isBounded
  have hxW : x ∈ W := ⟨⟨by linarith,le_rfl⟩,by linarith,le_rfl⟩
  let V : Region := (range a ∪ range b) ×ˢ (range c ∪ range d)
  have hV : V.Finite := ((finite_range a).union (finite_range b)).prod
    ((finite_range c).union (finite_range d))
  have hs := centers_finite ha hc (hw.sub (ha.1.union hV.isBounded))
  let S := hs.toFinset
  have mem (v : Plane) : v ∈ S ↔ v ∈ Λ ∧ v ∈ W - (Ω ∪ V) := hs.mem_toFinset
  have corner_mem {u v : ℝ} (h : u ∈ range a ∪ range b) (k : v ∈ range c ∪ range d) :
      bit (x-(u,v) ∈ S) = bit (x-(u,v) ∈ Λ) := by
    rw [mem,and_iff_left (show x-(u,v) ∈ W - (Ω ∪ V) from
      ⟨x,hxW,(u,v),Or.inr ⟨h,k⟩,rfl⟩)]
  let f := fun i (u y : Plane) => bit (y-u ∈ box (a i) (b i) (c i) (d i))
  let F := fun y => ∑ i, ∑ u ∈ S, f i u y
  have one (y : Plane) (hyw : y ∈ W) : F y = 1 := by
    obtain ⟨z,⟨hz,hz'⟩,hu⟩ := at_every_point ha hr hc y
    have hzS := (mem z).mpr ⟨hz,y,hyw,y-z,Or.inl hz',sub_sub_cancel _ _⟩
    unfold F f
    rw [Finset.sum_comm,Finset.sum_eq_single_of_mem z hzS,ht,bit_yes hz']
    intro u hu' hne
    rw [ht]
    exact bit_no fun h => hne (hu u ⟨((mem u).mp hu').1,h⟩)
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, ∀ u ∈ S,
      delta (f i u) x t = corners (fun v => bit (v=u)) x (a i) (b i) (c i) (d i) :=
    eventually_all.mpr fun i => (eventually_all_finite S.finite_toSet).mpr
      fun u _ => rectangle (hx i) (hy i) x u
  obtain ⟨t,he,ht'⟩ := (ev.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 from
    Ioo_mem_nhdsGT zero_lt_one)).exists
  have eq : delta F x t = 0 := by
    have h1 : x.1-t ∈ Icc (x.1-1) x.1 := by constructor <;> linarith [ht'.1,ht'.2]
    have h2 : x.2-t ∈ Icc (x.2-1) x.2 := by constructor <;> linarith [ht'.1,ht'.2]
    rw [delta,one _ hxW,one (x.1-t,x.2) ⟨h1,hxW.2⟩,one (x.1,x.2-t) ⟨hxW.1,h2⟩,
      one (x.1-t,x.2-t) ⟨h1,h2⟩]
    decide
  rw [← eq]
  unfold F
  rw [delta_sum Finset.univ (fun i y => ∑ u ∈ S, f i u y)]
  apply Finset.sum_congr rfl
  intro i _
  rw [delta_sum S (f i),Finset.sum_congr rfl (he i), sum_corners]
  have l : a i ∈ range a ∪ range b := Or.inl ⟨i,rfl⟩
  have r : b i ∈ range a ∪ range b := Or.inr ⟨i,rfl⟩
  have p : c i ∈ range c ∪ range d := Or.inl ⟨i,rfl⟩
  have q : d i ∈ range c ∪ range d := Or.inr ⟨i,rfl⟩
  rw [corners,corners,corner_mem l p,corner_mem r p,corner_mem l q,corner_mem r q]

end PlanarTiling.Mixed
