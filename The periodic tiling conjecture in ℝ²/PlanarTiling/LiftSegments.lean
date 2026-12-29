import PlanarTiling.TorusConvolution

/-! Lifting a projected segment incidence at a prescribed point. The same
left-edge uniqueness on the plane settles the multiplicity on the torus. -/
noncomputable section
namespace PlanarTiling.Splice
open Set MeasureTheory Function Corner Masks Cycle
variable {Λ : Region} {u v : Plane} {ι κ : Type}
variable {p : Plane} {t : Bool} {y : ℝ}

theorem vertical_anchor (i : Indices Λ u v t) (y : ℝ) :
    vertical (anchor t i) y = repCentre i.1 + ((i.2.val:ℝ),y) := by
  rw [vertical,anchor,basePoint,add_assoc]
  simp [Prod.mk_add_mk]

theorem lift_segment (hu : Period Λ u) (hv : Period Λ v) {i : Indices Λ u v t}
    (hy : y ∈ stripBand t i)
    (he : proj u v (vertical (anchor t i) y) = proj u v p) :
    ∃ a ∈ Λ, proj u v a = i.1.val ∧ Hits t p.1 p.2 i.2 a ∧ y = p.2 - a.2 := by
  let a : Plane := p - ((i.2.val:ℝ),y)
  rw [vertical_anchor,map_add] at he
  have h : proj u v a = proj u v (repCentre i.1) := by
    rw [show a = p - ((i.2.val:ℝ),y) from rfl,map_sub,← he,add_sub_cancel_right]
  have ha := (lattice_period hu hv h).mpr (repCentre_spec i.1).1
  have he' : y = p.2 - a.2 := by simp [a]
  exact ⟨a,ha,h.trans (repCentre_spec i.1).2,⟨by simp [a],he' ▸ hy⟩,he'⟩

theorem unique_segments (hc : Covers starTile Λ) (hu : Period Λ u) (hv : Period Λ v)
    (t : Bool) : Unambiguous u v (anchor (Λ := Λ) (u := u) (v := v) t) (stripBand t) := by
  intro i j y z hy hz he
  obtain ⟨a,ha,hpa,hna,hya⟩ := lift_segment hu hv hy he
  obtain ⟨b,hb,hpb,hnb,hzb⟩ := lift_segment (p := vertical (anchor t j) z) hu hv hz rfl
  obtain ⟨rfl,hn⟩ := hits_unique hc ha hb hna hnb
  exact ⟨Prod.ext (Subtype.ext (hpa.symm.trans hpb)) hn,hya.trans hzb.symm⟩

theorem projected_trace (hu : Period Λ u) (hv : Period Λ v) (t : Bool) (p : Plane) :
    proj u v p ∈ Shadow u v (anchor (Λ := Λ) (u := u) (v := v) t) (stripBand t) ↔
    Trace Λ t p.1 p.2 := by
  constructor
  · rintro ⟨i,y,hy,hg⟩
    obtain ⟨a,ha,_,h,_⟩ := lift_segment hu hv hy hg
    exact ⟨i.2,a,ha,h⟩
  rintro ⟨n,a,ha,hx,hy⟩
  let c : Centres Λ u v := ⟨proj u v a,a,ha,rfl⟩
  refine ⟨(c,n),p.2-a.2,hy,?_⟩
  have he : proj u v (repCentre c) = proj u v a := (repCentre_spec c).2
  rw [vertical_anchor,map_add,he,← map_add]
  congr 1
  ext
  · exact hx.symm
  · simp

theorem same_shadow (hc : Covers starTile Λ) (hd : det u v ≠ 0)
    (hu : Period Λ u) (hv : Period Λ v) :
    Shadow u v (anchor (Λ := Λ) (u := u) (v := v) false) (stripBand false) =
      Shadow u v (anchor (Λ := Λ) (u := u) (v := v) true) (stripBand true) := by
  obtain ⟨B⟩ := cell_of_full hc ⟨u,v,hd,hu,hv⟩
  ext g
  obtain ⟨p,rfl⟩ : ∃ p, proj u v p = g := QuotientAddGroup.mk'_surjective (spanL u v) g
  exact (projected_trace hu hv false p).trans ((trace_equal hc B p.1 p.2).trans
    (projected_trace hu hv true p).symm)

end PlanarTiling.Splice
