import PlanarTiling.CoordinateRing

/-! Leading-term cancellation in the outer variable needs no division
in the coefficient ring. -/
noncomputable section
namespace PlanarTiling.Coordinates
open Function Polynomial
variable {A : Type} [CommRing A] [Algebra ℂ A] {u v : A}

theorem minimal_degree (P : R → Prop) (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → a.natDegree ≤ b.natDegree := by
  classical
  have he : ∃ n, ∃ a, P a ∧ a.natDegree = n := by
    obtain ⟨a,ha⟩ := h
    exact ⟨_,a,ha,rfl⟩
  obtain ⟨a,ha,hn⟩ := Nat.find_spec he
  exact ⟨a,ha,fun b hb => hn.trans_le (Nat.find_min' he ⟨b,hb,rfl⟩)⟩

def multiplier (P Q : R) := C Q.leadingCoeff * (X:R) ^ (Q.natDegree - P.natDegree)
def remainder (P Q : R) := C P.leadingCoeff * Q - P * multiplier P Q

theorem degree_drop {P Q : R} (hp : P ≠ 0) (hq : Q ≠ 0)
    (he : P.natDegree ≤ Q.natDegree) (hn : remainder P Q ≠ 0) :
    (remainder P Q).natDegree < Q.natDegree := by
  have hp' := leadingCoeff_ne_zero.mpr hp
  have hq' := leadingCoeff_ne_zero.mpr hq
  apply natDegree_lt_natDegree hn
  have hd : (C P.leadingCoeff * Q).degree = (P * multiplier P Q).degree := by
    rw [degree_C_mul hp',degree_mul,multiplier,degree_C_mul_X_pow _ hq',
      degree_eq_natDegree hq,degree_eq_natDegree hp,← Nat.cast_add,Nat.add_sub_of_le he]
  have hl : (C P.leadingCoeff * Q).leadingCoeff = (P * multiplier P Q).leadingCoeff := by
    rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_mul,multiplier,leadingCoeff_C_mul_X_pow]
  exact (degree_sub_lt hd (mul_ne_zero (C_ne_zero.mpr hp') hq) hl).trans_eq (degree_C_mul hp')

theorem minimal_derivative [IsDomain A] (hu : Transcendental ℂ u) {P : R} (hp : P ≠ 0)
    (he : evalAt u v P = 0)
    (h : ∀ Q : R, Q ≠ 0 ∧ evalAt u v Q = 0 → P.natDegree ≤ Q.natDegree) :
    evalAt u v (dy P) ≠ 0 := by
  have hd : P.natDegree ≠ 0 := by
    intro hz
    have e := eq_C_of_natDegree_eq_zero hz
    have hn : P.coeff 0 ≠ 0 := fun h => hp (e.trans (by rw [h,map_zero]))
    exact nonzero_coeff hu hn (v := v) (by rw [← e]; exact he)
  rw [dy_eq]
  exact fun h' => (natDegree_derivative_lt hd).not_ge
    (h _ ⟨mt natDegree_eq_zero_of_derivative_eq_zero hd,h'⟩)

end PlanarTiling.Coordinates
