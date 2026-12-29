import PlanarTiling.RowGap
import PlanarTiling.Seams

/-! One representative per orbit. Only finitely many orbits of a
locally finite, invariant support meet a bounded range of heights. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function Metric

def orbitRep (u x : Plane) : Plane := (x : Plane ⧸ AddSubgroup.zmultiples u).out

variable {u a b : Plane} {B : Config}

theorem orbitRep_sub (u x : Plane) : orbitRep u x - x ∈ AddSubgroup.zmultiples u :=
  QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq _)

theorem orbitRep_eq (u a b : Plane) :
    orbitRep u a = orbitRep u b ↔ a-b ∈ AddSubgroup.zmultiples u := by
  constructor
  · intro he
    convert (AddSubgroup.zmultiples u).sub_mem (orbitRep_sub u b) (orbitRep_sub u a) using 1
    rw [he]
    abel
  · intro he
    exact congrArg Quotient.out (QuotientAddGroup.eq_iff_sub_mem.mpr he)

theorem orbitRep_idem (u a : Plane) : orbitRep u (orbitRep u a) = orbitRep u a :=
  (orbitRep_eq u _ _).mpr (orbitRep_sub _ _)

theorem Invariant.congr (hi : Invariant B u) (he : a-b ∈ AddSubgroup.zmultiples u) :
    B a = B b := by
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp he
  simpa only [hk,add_sub_cancel] using hi.zsmul k b

theorem area_orbit (he : a-b ∈ AddSubgroup.zmultiples u) : areaMap u a = areaMap u b := by
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp he
  rw [← sub_eq_zero,← map_sub,← hk,map_zsmul,area_self,smul_zero]

theorem orbitRep_finite (hu : u ≠ 0) (hi : Invariant B u) (hl : LocFinite (support B))
    {T : Set ℝ} (ht : Bornology.IsBounded T) :
    {a | B a ≠ 0 ∧ areaMap u a ∈ T ∧ orbitRep u a = a}.Finite := by
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball (0:ℝ)).mp ht
  obtain ⟨W,hW,hw⟩ := seam_window hu R
  refine ((hl _ hW).image (orbitRep u)).subset ?_
  rintro a ⟨ha,ht',he⟩
  have hh := hR ht'
  rw [mem_ball,Real.dist_eq,sub_zero] at hh
  obtain ⟨n,hn⟩ := hw _ hh
  have hm : a-n • u-a ∈ AddSubgroup.zmultiples u :=
    AddSubgroup.mem_zmultiples_iff.mpr ⟨-n,by rw [neg_zsmul]; abel⟩
  exact ⟨_,⟨by rwa [mem_support,hi.congr hm],hn⟩,((orbitRep_eq _ _ _).mpr hm).trans he⟩

theorem area_locFinite (hu : u ≠ 0) (hi : Invariant B u) (hl : LocFinite (support B)) :
    LocFinite (areaMap u '' support B) := by
  intro T ht
  apply ((orbitRep_finite hu hi hl ht).image (areaMap u)).subset
  rintro _ ⟨⟨x,hx,rfl⟩,hh⟩
  have he := orbitRep_sub u x
  exact ⟨_,⟨by rwa [hi.congr he],by rwa [area_orbit he],orbitRep_idem u x⟩,area_orbit he⟩

end PlanarTiling.Shift
