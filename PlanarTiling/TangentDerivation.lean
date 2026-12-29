import PlanarTiling.DescentDegree

/-! A derivation detecting a chosen transcendental coordinate descends
through the two-variable presentation. A minimal counterexample to
stability of the kernel would yield a smaller one. -/
noncomputable section
namespace PlanarTiling.Coordinates
open Function Polynomial
variable {A : Type} [CommRing A] [Algebra ℂ A] {u v : A}

def tangent (P : R) : Derivation ℂ R R := dy P • dx - dx P • dy

theorem tangent_eq (P Q : R) : tangent P Q = dy P * dx Q - dx P * dy Q := rfl

theorem tangent_self (P : R) : tangent P P = 0 := by rw [tangent_eq,mul_comm,sub_self]

theorem tangent_first (P : R) : tangent P x₁ = dy P := by
  rw [tangent_eq,dx_first,dy_first,mul_one,mul_zero,sub_zero]

theorem stable [IsDomain A] (hu : Transcendental ℂ u) {P : R} (hp : P ≠ 0)
    (he : evalAt u v P = 0)
    (h : ∀ Q : R, Q ≠ 0 ∧ evalAt u v Q = 0 → P.natDegree ≤ Q.natDegree) :
    ∀ Q, evalAt u v Q = 0 → evalAt u v (tangent P Q) = 0 := by
  by_contra! hb
  let Bad := fun Q => evalAt u v Q = 0 ∧ evalAt u v (tangent P Q) ≠ 0
  obtain ⟨Q,⟨hq,hb⟩,hm⟩ := minimal_degree Bad hb
  have hn (T : R) (ht : Bad T) : T ≠ 0 := fun e => ht.2 (by rw [e,map_zero,map_zero])
  have hr : Bad (remainder P Q) := by
    constructor
    · rw [remainder,map_sub,map_mul,map_mul,hq,he,mul_zero,zero_mul,sub_zero]
    rw [remainder,map_sub,Derivation.leibniz,Derivation.leibniz,tangent_self,
      smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,map_sub,map_add,map_add,
      map_mul,map_mul,map_mul,map_mul,he,hq,map_zero,zero_mul,zero_mul,mul_zero,
      add_zero,add_zero,sub_zero]
    exact mul_ne_zero (nonzero_coeff hu (leadingCoeff_ne_zero.mpr hp)) hb
  have hq' := hn Q ⟨hq,hb⟩
  exact (degree_drop hp hq' (h _ ⟨hq',hq⟩) (hn _ hr)).not_ge (hm _ hr)

theorem first_derivation [IsDomain A] (hu : Transcendental ℂ u)
    (hs : Surjective (evalAt u v)) : ∃ d : Derivation ℂ A A, d u ≠ 0 := by
  suffices hh : ∃ d : Derivation ℂ R R, (∀ Q, evalAt u v Q = 0 → evalAt u v (d Q) = 0) ∧
      evalAt u v (d x₁) ≠ 0 by
    obtain ⟨d,hd,h⟩ := hh
    refine ⟨Derivation.liftOfSurjective hs hd,?_⟩
    have he := Derivation.liftOfSurjective_apply hs hd x₁
    rw [evalAt_first] at he
    exact he ▸ h
  by_cases hh : ∃ P, P ≠ 0 ∧ evalAt u v P = 0
  · obtain ⟨P,⟨hp,he⟩,h⟩ := minimal_degree (fun P => P ≠ 0 ∧ evalAt u v P = 0) hh
    refine ⟨tangent P,stable hu hp he h,?_⟩
    rw [tangent_first]
    exact minimal_derivative hu hp he h
  refine ⟨dx,fun Q hQ => ?_,by rw [dx_first,map_one]; exact one_ne_zero⟩
  have he : Q = 0 := by_contra fun hn => hh ⟨Q,hn,hQ⟩
  rw [he,map_zero,map_zero]

end PlanarTiling.Coordinates
