import PlanarTiling.Rates
import PlanarTiling.Assembly

/-! Subdivide the horizontal period so commensurable shears coincide.
The integer adjustment is absorbed by the vertical index. -/
noncomputable section
namespace PlanarTiling
open Set MeasureTheory
namespace Rates

theorem rational_retraction : ∃ r : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, r (q:ℝ) = q := by
  let f := Algebra.linearMap ℚ ℝ
  have hi : Function.Injective f := Rat.cast_injective
  obtain ⟨r,hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨r,fun q => LinearMap.congr_fun hr q⟩

theorem normalize {I : Type} [Fintype I] (s : I → ℝ) :
    ∃ (h : ℕ) (z : I → ℤ) (r : I → ℝ), 0 < h ∧
      (∀ i, (h:ℝ)*s i = r i + z i) ∧
      ∀ i j, r i ≠ r j → ∀ q : ℚ, r i - r j ≠ (q:ℝ) := by
  obtain ⟨ρ,hρ⟩ := rational_retraction
  let x := fun i => (ρ (s i) : ℝ)
  obtain ⟨h,hh,hx⟩ := Rationalize.common_den x
  choose z hz using fun i => hx i ((Rationalize.rat_mem x i).mpr ⟨ρ (s i),rfl⟩)
  let r := fun i => (h:ℝ)*s i - (z i:ℝ)
  refine ⟨h,z,r,hh,fun _ => (sub_add_cancel _ _).symm,?_⟩
  have he (i : I) : ρ (r i) = 0 := by
    have es : (h:ℝ)*s i = h • s i := by rw [nsmul_eq_mul]
    have et : (z i:ℝ) = h • x i := by rw [nsmul_eq_mul,hz]
    unfold r
    rw [es,et,map_sub,map_nsmul,map_nsmul]
    unfold x
    rw [hρ,sub_self]
  intro i j hij q eq
  have hz' := congrArg ρ eq
  rw [map_sub,he,he,sub_self,hρ] at hz'
  rw [← hz',Rat.cast_zero] at eq
  exact hij (sub_eq_zero.mp eq)

def castIndex {n : ℕ} (h : ℕ) (z : Fin n → ℤ)
    (q : (Refined (fun _ : Fin n => h)) × ℤ × ℤ) : Fin n × ℤ × ℤ :=
  (q.1.1,q.2.1 - q.2.2 * z q.1.1,(q.1.2.val:ℤ)+(h:ℤ)*q.2.2)

theorem castIndex_bijective {n : ℕ} {h : ℕ} (hh : 0 < h) (z : Fin n → ℤ) :
    Function.Bijective (castIndex h z) := by
  let D := Refined (fun _ : Fin n => h)
  let e : D × ℤ × ℤ ≃ D × ℤ × ℤ :=
    { toFun := fun p => (p.1,p.2.2,p.2.1-p.2.2*z p.1.1)
      invFun := fun p => (p.1,p.2.2+p.2.1*z p.1.1,p.2.1)
      left_inv := by rintro ⟨i,a,b⟩; simp
      right_inv := by rintro ⟨i,a,b⟩; simp }
  let g := Equiv.prodCongr (Equiv.refl (Fin n)) (Equiv.prodComm ℤ ℤ)
  exact g.bijective.comp ((regroup_bijective (fun _ => h) (fun _ => hh)).comp e.bijective)

theorem classify {Ω : Region} (P : Presentation) (hP : Indexed Ω P.point) :
    ∃ (I : Type) (_ : Finite I) (B : Rates I) (D : I → Type) (_ : ∀ i, Finite (D i))
      (d : ∀ i, D i → Plane), Indexed Ω (B.points d) := by
  classical
  obtain ⟨h,z,r,hh,hr,ha⟩ := normalize P.shear
  let I := ↥(range r)
  let B : Rates I := {
    u := P.u
    w := (h:ℤ) • P.w
    hd := by
      have e : det P.u ((h:ℤ) • P.w) = (h:ℝ) * det P.u P.w := by
        rw [← Int.cast_smul_eq_zsmul ℝ,Int.cast_natCast]
        simp only [det,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
        ring
      rw [e]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hh.ne') P.independent
    s := fun i => i.val
    apart := by
      intro i j hn
      have ne : i.val ≠ j.val := fun e => hn (Subtype.ext e)
      obtain ⟨k,hk⟩ := i.property
      obtain ⟨l,hl⟩ := j.property
      rw [← hk,← hl] at ne ⊢
      exact ha k l ne }
  let R := Refined (fun _ : Fin P.n => h)
  let f := fun p : R => rangeFactorization r p.1
  let D := fun i : I => {p : R // f p = i}
  let d : ∀ i, D i → Plane := fun _ p =>
    P.offset p.val.1 + (p.val.2.val:ℤ) • P.other p.val.1
  let E := Equiv.prodCongr (Equiv.sigmaFiberEquiv f) (Equiv.refl (ℤ × ℤ))
  refine ⟨I,(finite_range r).to_subtype,B,D,fun _ => inferInstance,d,?_⟩
  apply hP.reindex (castIndex h z ∘ E) ((castIndex_bijective hh z).comp E.bijective)
  rintro ⟨⟨i,⟨⟨j,k⟩,hj⟩⟩,a,b⟩
  have hi : r j = i.val := congrArg Subtype.val hj
  have ev : B.v i = (h:ℤ) • P.other j - z j • P.u := by
    change (h:ℤ) • P.w + i.val • P.u = (h:ℤ) • (P.w+P.shear j • P.u) - z j • P.u
    rw [← hi,smul_add,add_sub_assoc]
    congr 1
    rw [← Int.cast_smul_eq_zsmul ℝ,Int.cast_natCast,smul_smul,hr,add_smul,
      Int.cast_smul_eq_zsmul,add_sub_cancel_right]
  change P.offset j + (k.val:ℤ) • P.other j + (a • P.u + b • B.v i) =
    P.offset j + (a-b*z j) • P.u + ((k.val:ℤ)+(h:ℤ)*b) • P.other j
  rw [ev,smul_sub,sub_zsmul,add_zsmul,mul_smul,mul_comm (h:ℤ),mul_smul]
  abel

end Rates
end PlanarTiling
