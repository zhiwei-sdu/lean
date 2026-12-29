import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-! Select a scalar image with maximal kernel among images still
surviving all prescribed factors. Each scalar on this image is either
injective or identically zero. -/
noncomputable section
namespace PlanarTiling.ScalarAction
open Function
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {S : Submonoid R} {q r : R}

def times (V : Type) [AddCommGroup V] [Module R V] (q : R) : V →ₗ[R] V :=
  q • LinearMap.id

def Active (S : Submonoid R) (V : Type) [AddCommGroup V] [Module R V] (q : R) :=
  ∀ s ∈ S, ∃ x : V, (s*q) • x ≠ 0

def Best (S : Submonoid R) (V : Type) [AddCommGroup V] [Module R V] (q : R) :=
  Active S V q ∧ ∀ a : R, Active S V a → ¬LinearMap.ker (times V q) < LinearMap.ker (times V a)

theorem choose_best [IsNoetherian R V] (h : Active S V (1:R)) :
    ∃ q, Best S V q := by
  let s := {K : Submodule R V | ∃ a : R, Active S V a ∧ K = LinearMap.ker (times V a)}
  obtain ⟨K,⟨a,ha,rfl⟩,he⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian R V) s ⟨_,1,h,rfl⟩
  exact ⟨a,ha,fun b hb => he _ ⟨b,hb,rfl⟩⟩

theorem Best.cancel (h : Best S V q) (hr : Active S V (r*q)) {x : V}
    (hx : (r*q) • x = 0) : q • x = 0 := by
  have hle : LinearMap.ker (times V q) ≤ LinearMap.ker (times V (r*q)) := by
    intro y hy
    change q • y = 0 at hy
    change (r*q) • y = 0
    rw [mul_smul,hy,smul_zero]
  have hk : LinearMap.ker (times V (r*q)) ≤ LinearMap.ker (times V q) :=
    by_contra fun hn => h.2 _ hr (lt_of_le_not_ge hle hn)
  exact hk hx

theorem Best.mult (h : Best S V q) (hr : r ∈ S) : Active S V (r*q) := by
  intro s hs
  rw [← mul_assoc]
  exact h.1 _ (S.mul_mem hs hr)

theorem Best.inactive (h : Best S V q) (hr : ¬Active S V (r*q)) (x : V) :
    r • q • x = 0 := by
  unfold Active at hr
  push_neg at hr
  obtain ⟨s,hs,hz⟩ := hr
  rw [smul_comm]
  apply h.cancel (h.mult hs)
  rw [mul_smul,smul_comm q r,← mul_smul,← mul_smul,mul_assoc]
  exact hz x

def Pure (R V : Type) [CommRing R] [AddCommGroup V] [Module R V] :=
  ∀ (r : R) (x : V), r • x = 0 → (∀ y : V, r • y = 0) ∨ x = 0

theorem Best.pure (h : Best S V q) : Pure R (LinearMap.range (times V q)) := by
  rintro r ⟨_,x,rfl⟩ hx
  by_cases hr : Active S V (r*q)
  · right
    apply Subtype.ext
    apply h.cancel hr
    rw [mul_smul]
    exact congrArg Subtype.val hx
  left
  rintro ⟨_,y,rfl⟩
  exact Subtype.ext (h.inactive hr y)

theorem Best.survives (h : Best S V q) :
    Active S (LinearMap.range (times V q)) (1:R) := by
  intro s hs
  obtain ⟨x,hx⟩ := h.1 s hs
  rw [mul_one]
  rw [mul_smul] at hx
  exact ⟨(times V q).rangeRestrict x,fun he => hx (congrArg Subtype.val he)⟩

end PlanarTiling.ScalarAction
