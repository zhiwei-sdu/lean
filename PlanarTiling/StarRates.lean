import PlanarTiling.SingleRate
import PlanarTiling.Sharp

/-! The exact two-rate model for (6.1), including its common square
period and the lower bound over every possible replacement tiling. -/
noncomputable section
namespace PlanarTiling
open Masks Construction

theorem D_beta_irrational (q : ℚ) : (D:ℝ)*beta ≠ (q:ℝ) := by
  intro h
  apply beta_times_int (Int.natCast_ne_zero.mpr q.den_ne_zero) q.num
  rw [Rat.cast_def,eq_div_iff (Nat.cast_ne_zero.mpr q.den_ne_zero)] at h
  push_cast
  rw [← h]
  ring

theorem active_stable (a : Matching) (b : Bool) (p z : ℤ × ℤ) :
    Active a b p.1 p.2 ↔ Active a b (p+(N:ℤ) • z).1 (p+(N:ℤ) • z).2 := by
  rw [← active_mod a b p.1 p.2,← active_mod a b (p+(N:ℤ) • z).1 (p+(N:ℤ) • z).2]
  have e : (N:ℤ)*z.2 = (D:ℤ)*(2*z.2) := by
    rw [show (N:ℤ) = (D:ℤ)*2 by decide,mul_assoc]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
  rw [zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,e,Int.add_mul_emod_self_left,Int.add_mul_emod_self_left]

def verticalScale : Plane ≃ₗ[ℝ] Plane :=
  have hn : (D:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  { toFun := fun p => (p.1,p.2/(D:ℝ))
    invFun := fun p => (p.1,p.2*(D:ℝ))
    left_inv := by intro p; simp [div_mul_cancel₀ _ hn]
    right_inv := by intro p; simp [mul_div_cancel_right₀ _ hn]
    map_add' := by intro p q; simp [add_div]
    map_smul' := by intro c p; simp [mul_div_assoc] }

def starModel (a : Matching) : IntegerModel Bool where
  E := verticalScale
  H := N
  positive := by decide
  slope := fun b => (D:ℝ)*Slope b
  sites := fun b => {p | Active a b p.1 p.2}
  stable := active_stable a
  apart := by
    intro i j h q
    cases i <;> cases j
    · exact (h rfl).elim
    · simp only [Slope,Bool.false_eq_true,if_false,if_true,mul_zero,zero_sub]
      intro e
      exact D_beta_irrational (-q) (by rw [Rat.cast_neg,← e,neg_neg])
    · simpa only [Slope,Bool.false_eq_true,if_false,if_true,mul_zero,sub_zero] using
        D_beta_irrational q
    · exact (h rfl).elim

theorem star_scale (a : Matching) (b : Bool) (p : ℤ × ℤ) :
    (starModel a).E (shearPoint ((starModel a).slope b) p) = center b p.1 p.2 := by
  have hn : (D:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  apply Prod.ext
  · rfl
  · change ((p.2:ℝ) + D * Slope b * p.1) / D = Slope b * (p.1:ℝ) + p.2/D
    field_simp
    ring

theorem star_model_realizes {a : Matching} (he : ExcludesZero a) :
    (starModel a).Realizes (centers a) := by
  constructor
  · intro x
    constructor
    · rintro ⟨b,h,q,ha,rfl⟩
      exact ⟨b,(h,q),ha,star_scale a b _⟩
    · rintro ⟨b,⟨h,q⟩,ha,rfl⟩
      exact ⟨b,h,q,ha,(star_scale a b (h,q)).symm⟩
  · intro i j p hp q hq e
    have h := congrArg (starModel a).E e
    rw [star_scale,star_scale] at h
    exact (center_unique he hp hq h).1

theorem star_two_rates :
    (∃ Γ, Covers starTile Γ ∧ ∃ M : IntegerModel Bool, M.Realizes Γ) ∧
    ¬(∃ Γ, Covers starTile Γ ∧ ∃ M : IntegerModel Unit, M.Realizes Γ) := by
  obtain ⟨a,he,pa⟩ := make_pairs partial_family
  refine ⟨⟨centers a,covers_of_horizontal (horizontal_of_pairs partial_family pa),
    starModel a,star_model_realizes he⟩,?_⟩
  rw [one_rate_iff star_admissible]
  rintro ⟨Γ,hg,hf⟩
  exact star_no_full Γ hg hf

end PlanarTiling
