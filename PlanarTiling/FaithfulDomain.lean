import PlanarTiling.MaximalKernel
import PlanarTiling.SeparatingCoordinates
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The annihilator of the selected image is prime. Its quotient
provides the domain for the separating coordinates. -/
noncomputable section
namespace PlanarTiling.ScalarAction
open Function
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {S : Submonoid R} {q r : R}

abbrev ann (R V : Type) [CommRing R] [AddCommGroup V] [Module R V] :=
  Module.annihilator R V

theorem Active.avoids (h : Active S V (1:R)) (hr : r ∈ S) : r ∉ ann R V := by
  obtain ⟨x,hx⟩ := h r hr
  rw [mul_one] at hx
  exact fun e => hx (Module.mem_annihilator.mp e x)

theorem Pure.prime (h : Pure R V) (hs : Active S V (1:R)) : (ann R V).IsPrime := by
  apply Ideal.isPrime_iff.mpr
  constructor
  · exact fun e => hs.avoids S.one_mem (by rw [e]; exact Submodule.mem_top)
  intro x y hxy
  by_cases he : x ∈ ann R V
  · exact Or.inl he
  right
  apply Module.mem_annihilator.mpr
  intro a
  have hx := Module.mem_annihilator.mp hxy a
  rw [mul_smul] at hx
  exact (h x _ hx).resolve_left fun hh => he (Module.mem_annihilator.mpr hh)

theorem Pure.reflects (h : Pure R V) : Reflects R (R ⧸ ann R V) V := by
  intro r a
  rw [Ideal.Quotient.algebraMap_eq,Ideal.Quotient.eq_zero_iff_mem,Module.mem_annihilator]
  refine ⟨h _ _,?_⟩
  rintro (e|rfl)
  · exact e a
  exact smul_zero _

theorem Pure.coordinate [IsNoetherian R V] (h : Pure R V)
    (hs : Active S V (1:R)) {a : V} (ha : a ≠ 0) :
    ∃ f : V →ₗ[R] (R ⧸ ann R V), f a ≠ 0 := by
  haveI := h.prime hs
  exact separate h.reflects ha

end PlanarTiling.ScalarAction
