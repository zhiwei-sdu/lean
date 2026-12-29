import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Noetherian.Basic

/-! Extend a nonzero coordinate to a larger submodule when the new
cyclic summand has trivial intersection with the old domain. -/
noncomputable section
namespace PlanarTiling.ScalarAction
open Function
variable {R B V W : Type} [CommRing R] [CommRing B] [Algebra R B]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

def descent (p : W →ₗ[R] V) (g : W →ₗ[R] B) (h : LinearMap.ker p ≤ LinearMap.ker g) :
    LinearMap.range p →ₗ[R] B :=
  ((LinearMap.ker p).liftQ g h).comp p.quotKerEquivRange.symm.toLinearMap

theorem descent_eq (p : W →ₗ[R] V) (g : W →ₗ[R] B) (h : LinearMap.ker p ≤ LinearMap.ker g)
    (w : W) (hw : p w ∈ LinearMap.range p) : descent p g h ⟨p w,hw⟩ = g w := by
  rw [descent,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

def Visible (B : Type) [CommRing B] [Algebra R B] (v : V) (U : Submodule R V) :=
  ∃ (f : U →ₗ[R] B) (hv : v ∈ U), f ⟨v,hv⟩ ≠ 0

theorem visible_larger {U : Submodule R V} {v y : V} (h : Visible B v U) (hy : y ∉ U)
    (hh : ∀ r : R, r • y ∈ U → r • y = 0) :
    ∃ K : Submodule R V, U < K ∧ Visible B v K := by
  obtain ⟨f,hv,hf⟩ := h
  let p : (U × R) →ₗ[R] V := U.subtype.coprod (LinearMap.toSpanSingleton R V y)
  let g : (U × R) →ₗ[R] B := f.coprod 0
  have hp (a : U) (r : R) : p (a,r) = a.val + r • y := rfl
  have hk : LinearMap.ker p ≤ LinearMap.ker g := by
    rintro ⟨a,r⟩ ha
    rw [LinearMap.mem_ker,hp] at ha
    have e : r • y ∈ U := (eq_neg_of_add_eq_zero_right ha).symm ▸ U.neg_mem a.property
    rw [hh r e,add_zero] at ha
    have he : a = 0 := Subtype.ext ha
    rw [he]
    change f 0 + 0 = 0
    rw [map_zero,add_zero]
  have hin (a : U) : p (a,0) = a.val := by rw [hp,zero_smul,add_zero]
  have hm : U ≤ LinearMap.range p := fun a ha => ⟨_,hin ⟨a,ha⟩⟩
  refine ⟨LinearMap.range p,⟨hm,fun h' => hy (h' ?_)⟩,descent p g hk,hm hv,?_⟩
  · exact ⟨(0,1),by rw [hp,one_smul,Submodule.coe_zero,zero_add]⟩
  have hw : (⟨v,hm hv⟩ : LinearMap.range p) = p.rangeRestrict (⟨v,hv⟩,0) :=
    Subtype.ext (hin ⟨v,hv⟩).symm
  rw [hw]
  have e := descent_eq p g hk (⟨v,hv⟩,0) (LinearMap.mem_range_self _ _)
  change descent p g hk (p.rangeRestrict (⟨v,hv⟩,0)) = f ⟨v,hv⟩ + 0 at e
  rw [e,add_zero]
  exact hf

end PlanarTiling.ScalarAction
