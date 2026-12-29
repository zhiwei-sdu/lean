import PlanarTiling.RowReps
import PlanarTiling.VerticalVector

/-! Periodize a bounded, compactly supported integer kernel in one
direction. All relevant translates lie in a uniform finite window. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function
open scoped Pointwise

def orbitKernel (F : Config) (u : Plane) : Config :=
  conv F (lamp (AddSubgroup.zmultiples u : Region))

variable {u : Plane} {F : Config} {A : ℝ}

theorem cyclic_local (hu : u ≠ 0) : LocFinite (AddSubgroup.zmultiples u : Region) := by
  obtain ⟨v,hv⟩ := det_surj u hu 1
  apply (lattice_locFinite (show det u v ≠ 0 from hv ▸ one_ne_zero)).mono
  intro a ha
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
  exact ⟨k,0,by rw [hk,zero_smul,add_zero]⟩

theorem kernel_period (F : Config) (u : Plane) : Invariant (orbitKernel F u) u := by
  intro x
  have h : (fun a => lamp (AddSubgroup.zmultiples u : Region) (a+u)) =
      lamp (AddSubgroup.zmultiples u : Region) := by
    funext a
    have hm := AddSubgroup.mem_zmultiples u
    simp only [lamp,SetLike.mem_coe,AddSubgroup.add_mem_cancel_right _ hm]
  rw [orbitKernel,← conv_shift,h]

theorem kernel_cross (hc : CrossBound (areaMap u) A F) :
    CrossBound (areaMap u) A (orbitKernel F u) := by
  intro x hx
  by_contra hn
  apply hx
  apply finsum_eq_zero_of_forall_eq_zero
  intro a
  by_cases ha : a ∈ AddSubgroup.zmultiples u
  · have he : x-(x-a) ∈ AddSubgroup.zmultiples u := by rwa [sub_sub_cancel]
    have h : F (x-a) = 0 := by
      by_contra h
      exact hn (by rw [area_orbit he]; exact hc _ h)
    rw [h,mul_zero]
  · rw [lamp_off ha,zero_mul]

theorem kernel_limited (hu : u ≠ 0) (hb : Bornology.IsBounded (support F))
    (hl : Limited F) : Limited (orbitKernel F u) := by
  classical
  obtain ⟨R,_,hr⟩ := area_bound hb u
  obtain ⟨W,hW,hw⟩ := seam_window hu (R+1)
  obtain ⟨B,hB⟩ := hl
  let M := lamp (AddSubgroup.zmultiples u : Region)
  have hm : LocFinite (support M) := by rw [show support M = _ from lamp_support _]; exact cyclic_local hu
  let s := (hm _ (hW.sub hb)).toFinset
  have he (x : Plane) (hx : x ∈ W) :
      orbitKernel F u x = act (mask ℤ s M (fun a => -a)) F x := by
    have hs : support (fun a => M a * F (x-a)) ⊆ (s : Region) := by
      intro a ha
      exact (hm _ (hW.sub hb)).mem_toFinset.mpr ⟨left_ne_zero_of_mul ha,
        ⟨x,hx,x-a,right_ne_zero_of_mul ha,sub_sub_cancel _ _⟩⟩
    change conv F M x = _
    rw [conv,finsum_eq_sum_of_support_subset _ hs,mask_apply]
    simp only [Int.cast_id,sub_eq_add_neg]
  refine ⟨mass s M * B,fun x => ?_⟩
  by_cases hz : orbitKernel F u x = 0
  · simp [hz]
  have hc : CrossBound (areaMap u) R F := fun y hy => (hr y hy).le
  obtain ⟨n,hn⟩ := hw x (by linarith [kernel_cross hc x hz])
  have hv := (kernel_period F u).zsmul n (x-n • u)
  rw [sub_add_cancel] at hv
  rw [hv,he _ hn]
  exact mask_bound _ _ _ hB _

end PlanarTiling.Shift
