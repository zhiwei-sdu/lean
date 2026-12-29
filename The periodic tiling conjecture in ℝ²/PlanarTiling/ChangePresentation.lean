import PlanarTiling.PlaneEquiv
import PlanarTiling.SingleRate

/-! Transport the normal form (1.1) through any invertible linear
change, reorthogonalizing its common transverse vector. -/
noncomputable section
namespace PlanarTiling
open Set Function

def coordinatesOf {u v : Plane} (hd : det u v ≠ 0) : Change :=
  LinearEquiv.toContinuousLinearEquiv ({
    toFun := frame u v
    invFun := coords u v
    left_inv := coords_frame hd
    right_inv := frame_coords hd
    map_add' := by
      intro x y
      simp only [frame,Prod.fst_add,Prod.snd_add,add_smul]
      abel
    map_smul' := by
      intro r x
      simp only [frame,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_smul,smul_add,
        RingHom.id_apply] } : Plane ≃ₗ[ℝ] Plane)

theorem vertical_change {u : Plane} (h : u ≠ 0) :
    ∃ e : Change, e u = (0,1) := by
  have hd : det (u.2,-u.1) u ≠ 0 := by
    unfold det
    intro hz
    have hx : u.1 = 0 := by nlinarith [sq_nonneg u.2]
    have hy : u.2 = 0 := by nlinarith [sq_nonneg u.1]
    exact h (Prod.ext hx hy)
  refine ⟨(coordinatesOf hd).symm,?_⟩
  apply (coordinatesOf hd).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change u = frame _ _ (0,1)
  simp [frame]

theorem Change.presentation (e : Change) {Λ : Region} {P : Presentation}
    (hr : P.Realizes Λ) : ∃ Q : Presentation, Q.Realizes (e '' Λ) := by
  let u := e P.u
  let w := e P.w
  have hd : det u w ≠ 0 := independent_image e.toLinearEquiv P.independent
  let r := (u.1*w.1+u.2*w.2)/(u.1^2+u.2^2)
  have hn : u.1^2+u.2^2 ≠ 0 := by
    intro h
    have hx : u.1 = 0 := by nlinarith [sq_nonneg u.2]
    have hy : u.2 = 0 := by nlinarith [sq_nonneg u.1]
    exact hd (by simp [hx,hy,det])
  let Q : Presentation := {
    n := P.n
    positive := P.positive
    u := u
    w := w - r • u
    orthogonal := by
      simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,r]
      field_simp
      ring
    independent := by
      have eq : det u (w - r • u) = det u w := by
        simp only [det,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
        ring
      rwa [eq]
    offset := e ∘ P.offset
    shear := fun i => r + P.shear i }
  have ho (i : Fin P.n) : Q.other i = e (P.other i) := by
    simp only [Presentation.other,Q,u,w,add_smul,map_add,map_smul]
    abel
  have eq : Q.point = e ∘ P.point := by
    funext q
    simp only [Presentation.point,ho,comp_apply,map_add,map_zsmul]
    rfl
  refine ⟨Q,?_⟩
  unfold Presentation.Realizes
  rw [hr.2,eq,range_comp]
  exact ⟨e.injective.comp hr.1,rfl⟩

end PlanarTiling
