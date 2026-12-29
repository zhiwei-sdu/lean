import PlanarTiling.MassTransfer

/-! The quotient by the zero subgroup lets the signed corner formulas
be used on the plane without imposing any periods. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function Corner Mixed

abbrev Flat := Tor 0 0

def back : Flat →+ Plane :=
  QuotientAddGroup.lift _ (AddMonoidHom.id Plane) (by
    rintro x ⟨a,b,rfl⟩
    simp)

def reflected (Λ : Region) (t : Flat) : ℤ := lamp Λ (-back t)

variable {u v : Plane} {Λ Ω : Region} {p : GR Flat} {q : Flat →+ ℝ}

theorem back_at (x : Plane) : back (proj 0 0 x) = x := rfl

theorem reflected_atom (Λ : Region) (x y : Plane) :
    act (atom 0 0 y) (reflected Λ) (proj 0 0 (-x)) = bit (x-y ∈ Λ) := by
  rw [atom,act_single,one_mul,reflected,← map_add,back_at,neg_add,neg_neg]
  rw [← sub_eq_add_neg]
  rfl

theorem reflected_corners (hc : Covers starTile Λ) :
    act (signedCorners 0 0) (reflected Λ) = 0 := by
  funext t
  obtain ⟨x,rfl⟩ := (show Surjective (proj 0 0) from QuotientAddGroup.mk'_surjective _) t
  have he := star_corners hc (-x)
  rw [signedCorners,act_sum,Pi.zero_apply,← he]
  apply Finset.sum_congr rfl
  intro i _
  have h (y : Plane) :
      act (atom 0 0 y) (reflected Λ) (proj 0 0 x) = bit (-x-y ∈ Λ) := by
    simpa only [neg_neg] using reflected_atom Λ (-x) y
  simp only [four,corners,act_add,act_sub,h]

theorem finite_labels (h : CosetCover Λ u v)
    (hu : q (proj 0 0 u) = 0) (hv : q (proj 0 0 v) = 0) :
    (q '' support (reflected Λ)).Finite := by
  obtain ⟨T,ht,hT⟩ := h
  refine (ht.image (fun x => -q (proj 0 0 x))).subset ?_
  rintro _ ⟨t,hw,rfl⟩
  obtain ⟨x,rfl⟩ := (show Surjective (proj 0 0) from QuotientAddGroup.mk'_surjective _) t
  have hx : -x ∈ Λ := by
    rw [← lamp_support Λ]
    exact hw
  obtain ⟨a,ha,m,n,e⟩ := hT _ hx
  have he := congrArg q (congrArg (proj 0 0) e)
  simp only [map_sub,map_neg,map_add,map_zsmul,hu,hv,smul_zero,zero_add] at he
  exact ⟨a,ha,by linarith⟩

theorem restrict_reflected (h : CosetCover Λ u v)
    (hu : q (proj 0 0 u) = 0) (hv : q (proj 0 0 v) = 0)
    (he : act p (reflected Λ) = 0) (c : ℝ) :
    act (phase q c p) (reflected Λ) = 0 :=
  separate_config (finite_labels h hu hv) (fun _ => lamp_bound _ _) he c

theorem reflected_mass (ha : Admissible Ω) (hc : Covers Ω Λ)
    (h : act p (reflected Λ) = 0) : Corner.mass p = 0 := by
  have he (x : Plane) : ∑ t ∈ p.support, p t * lamp Λ (x+ -back t) = 0 := by
    have e := congrFun h (proj 0 0 (-x))
    simpa only [as_sum,reflected,map_add,back_at,neg_add,neg_neg,Pi.zero_apply] using e
  have hz := complement_mass ha hc p.support (fun t => p t) (fun t => -back t) he
  rw [← expand p,map_sum]
  simp only [mass_single,← Int.cast_sum,hz,Int.cast_zero]

theorem test_reflected (ha : Admissible Ω) (hc : Covers Ω Λ)
    (h : CosetCover Λ u v) (hu : q (proj 0 0 u) = 0) (hv : q (proj 0 0 v) = 0)
    (he : act p (reflected Λ) = 0) (φ : ℝ → ℝ) : test (fun t => φ (q t)) p = 0 := by
  classical
  rw [← sum_part q p,map_sum]
  apply Finset.sum_eq_zero
  intro c _
  have hz : Corner.mass (part q p c) = 0 :=
    reflected_mass ha hc (restrict_reflected h hu hv he c)
  rw [test_part,hz,zero_mul]

end PlanarTiling.Shift
