import PlanarTiling.MainTheorems
import PlanarTiling.ChangePresentation

/-! Explicit orthonormal coordinates for Equation (1.1). The
normed-space instance on pairs is the maximum norm, so Euclidean
orthogonality is stated using the dot product itself. -/
noncomputable section
namespace PlanarTiling
open Set Function MeasureTheory
open scoped Pointwise
variable {Ω Λ A : Region} {P : Presentation} {e : Change} {p q : Plane} {t N : ℝ}

def dot (x y : Plane) : ℝ := x.1*y.1 + x.2*y.2

def OrthogonalMap (e : Change) : Prop := ∀ x y, dot (e x) (e y) = dot x y

theorem positive_length (hp : p ≠ 0) :
    ∃ x : ℝ, 0 < x ∧ x*x = dot p p := by
  have h : 0 < dot p p := by
    unfold dot
    by_contra! hn
    exact hp (Prod.ext (by change p.1 = 0; nlinarith [sq_nonneg p.2])
      (by change p.2 = 0; nlinarith [sq_nonneg p.1]))
  exact ⟨_,Real.sqrt_pos_of_pos h,Real.mul_self_sqrt h.le⟩

theorem unit_frame (hp : dot p p = 1) (hq : dot q q = 1) (ho : dot p q = 0)
    (hd : det p q ≠ 0) : OrthogonalMap (coordinatesOf hd) := by
  intro x y
  change dot (frame p q x) (frame p q y) = dot x y
  simp only [frame,dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  unfold dot at hp hq ho
  linear_combination x.1*y.1*hp + x.2*y.2*hq + (x.1*y.2 + x.2*y.1)*ho

theorem OrthogonalMap.inv (h : OrthogonalMap e) : OrthogonalMap e.symm := by
  intro x y
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using (h (e.symm x) (e.symm y)).symm

theorem Presentation.orthogonal_axes (P : Presentation) :
    ∃ (e : Change) (t N : ℝ), OrthogonalMap e ∧ 0 < t ∧ 0 < N ∧
      e P.u = (0,t) ∧ e P.w = (N,0) := by
  obtain ⟨t,ht,ht'⟩ := positive_length P.nonzero
  have hw : P.w ≠ 0 := fun h => P.independent (by simp [det,h])
  obtain ⟨N,hN,hN'⟩ := positive_length hw
  let x := N⁻¹ • P.w
  let y := t⁻¹ • P.u
  have hx : dot x x = 1 := by
    rw [show dot x x = N⁻¹ * N⁻¹ * dot P.w P.w by
      simp only [x,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring,← hN']
    field_simp
  have hy : dot y y = 1 := by
    rw [show dot y y = t⁻¹ * t⁻¹ * dot P.u P.u by
      simp only [y,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring,← ht']
    field_simp
  have ho : dot x y = 0 := by
    simp only [dot,x,y,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination (N⁻¹ * t⁻¹) * P.orthogonal
  have hd : det x y ≠ 0 := by
    have he : det x y = -(N⁻¹ * t⁻¹ * det P.u P.w) := by
      simp only [det,x,y,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    rw [he]
    exact neg_ne_zero.mpr (mul_ne_zero (by positivity) P.independent)
  refine ⟨(coordinatesOf hd).symm,t,N,(unit_frame hx hy ho hd).inv,ht,hN,?_,?_⟩
  · apply (coordinatesOf hd).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change P.u = frame x y (0,t)
    simp only [frame,zero_smul,zero_add,y,smul_inv_smul₀ ht.ne']
  apply (coordinatesOf hd).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change P.w = frame x y (N,0)
  simp only [frame,zero_smul,add_zero,x,smul_inv_smul₀ hN.ne']

end PlanarTiling
