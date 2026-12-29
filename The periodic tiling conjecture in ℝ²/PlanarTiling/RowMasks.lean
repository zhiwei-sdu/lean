import PlanarTiling.FiberSum

/-! The finite mask on a row consists of the negatives of one
representative per orbit, with its original signed weight. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function AddMonoidAlgebra
variable {u : Plane} {B : Config}

structure Axial (u : Plane) (B : Config) : Prop where
  ne : u ≠ 0
  inv : Invariant B u
  locally : LocFinite (support B)

namespace Axial
variable (h : Axial u B)

def centers (h : Axial u B) (t : ℝ) : Finset Plane :=
  (orbitRep_finite h.ne h.inv h.locally (finite_singleton t).isBounded).toFinset

theorem mem_centers {a : Plane} {t : ℝ} :
    a ∈ h.centers t ↔ B a ≠ 0 ∧ areaMap u a = t ∧ orbitRep u a = a := by
  simp only [centers,Finite.mem_toFinset,mem_setOf_eq,mem_singleton_iff]

def masks (h : Axial u B) (t : ℝ) : Pol := mask ℤ (h.centers t) B (fun a => -a)

theorem masks_row (t : ℝ) : Row (areaMap u) t (h.masks t) := by
  classical
  intro a ha
  rw [Finsupp.mem_support_iff,masks,mask,Finsupp.finset_sum_apply] at ha
  obtain ⟨b,hb,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have he : -b = a := by
    by_contra he
    exact hn (by rw [single_apply,if_neg he])
  rw [← he,map_neg,(h.mem_centers.mp hb).2.1]

theorem masks_graded : Graded (areaMap u) h.masks := by
  refine ⟨h.masks_row,(area_locFinite h.ne h.inv h.locally).mono ?_⟩
  intro t ht
  by_contra he
  have hem : h.centers t = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨hb,ht',_⟩ := h.mem_centers.mp ha
    exact he ⟨a,hb,ht'⟩
  exact ht (by simp [masks,mask,hem])

end Axial

open Classical in
def orbitTerm (u : Plane) (F : Config) (x a b : Plane) : ℤ :=
  if b-a ∈ AddSubgroup.zmultiples u then F (x-b) else 0

theorem orbitTerm_sum (u : Plane) (F : Config) (x a : Plane) :
    orbitKernel F u (x + -a) = ∑ᶠ b, orbitTerm u F x a b := by
  classical
  apply finsum_eq_of_bijective _ (Equiv.addRight a).bijective
  intro b
  simp only [Equiv.coe_addRight,orbitTerm,add_sub_cancel_right]
  by_cases he : b ∈ AddSubgroup.zmultiples u
  · rw [lamp_on he,one_mul,if_pos he,show x + -a - b = x - (b+a) by abel]
  · rw [lamp_off he,zero_mul,if_neg he]

theorem orbitTerm_single (h : Axial u B) (F : Config) (t : ℝ) (x b : Plane) :
    ∑ a ∈ h.centers t, B a * orbitTerm u F x a b =
      if areaMap u b = t then B b * F (x-b) else 0 := by
  classical
  have hf (a : Plane) (ha : a ∈ h.centers t)
      (he : b-a ∈ AddSubgroup.zmultiples u) : B b ≠ 0 ∧ areaMap u b = t := by
    rw [h.inv.congr he,area_orbit he]
    exact ⟨(h.mem_centers.mp ha).1,(h.mem_centers.mp ha).2.1⟩
  by_cases hv : B b ≠ 0 ∧ areaMap u b = t
  · have hm : orbitRep u b ∈ h.centers t := by
      rw [h.mem_centers,h.inv.congr (orbitRep_sub _ _),area_orbit (orbitRep_sub _ _)]
      exact ⟨hv.1,hv.2,orbitRep_idem _ _⟩
    have he : b - orbitRep u b ∈ AddSubgroup.zmultiples u :=
      (orbitRep_eq _ _ _).mp (orbitRep_idem u b).symm
    rw [Finset.sum_eq_single_of_mem _ hm,orbitTerm,if_pos he,
      h.inv.congr (orbitRep_sub _ _),if_pos hv.2]
    intro a ha hn
    have he : b-a ∉ AddSubgroup.zmultiples u := by
      intro he
      exact hn ((h.mem_centers.mp ha).2.2.symm.trans ((orbitRep_eq _ _ _).mpr he).symm)
    rw [orbitTerm,if_neg he,mul_zero]
  · rw [Finset.sum_eq_zero (fun a ha => by
      rw [orbitTerm,if_neg (fun he => hv (hf a ha he)),mul_zero])]
    split
    · rename_i ht
      rw [show B b = 0 from Classical.byContradiction fun hn => hv ⟨hn,ht⟩,zero_mul]
    · rfl

end PlanarTiling.Shift
