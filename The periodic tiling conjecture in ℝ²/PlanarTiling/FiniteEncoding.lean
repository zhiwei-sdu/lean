import PlanarTiling.RowWitness
import PlanarTiling.RateClasses
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! A rational projection separating a finite palette can be scaled so
that its values there are integers. No continuity of the projection is
used. Measurability is inherited through the finite range. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory
open scoped Pointwise
variable {I : Type} [Fintype I] {K : Type} [Field K]
variable {U : Set ℂ}

theorem separate_nonzero (hu : U.Finite) :
    ∃ r : ℂ →ₗ[ℚ] ℚ, ∀ x ∈ U, x ≠ 0 → r x ≠ 0 := by
  classical
  induction U,hu using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x S _ hs ih =>
    obtain ⟨r,hr⟩ := ih
    by_cases hx : x = 0
    · exact ⟨r,by simpa [hx] using hr⟩
    have hn : x ∉ (⊥ : Submodule ℚ ℂ) := by simpa
    obtain ⟨f,_,hf⟩ := LinearMap.exists_extend_of_notMem
      (0 : (⊥ : Submodule ℚ ℂ) →ₗ[ℚ] ℚ) hn 1
    obtain ⟨q,hq⟩ := ((hs.insert x).image fun y => -(r y)/f y).exists_notMem
    refine ⟨r+q • f,?_⟩
    intro y hy hn' he
    change r y + q*f y = 0 at he
    by_cases hfy : f y = 0
    · rcases hy with h|h
      · exact one_ne_zero (hf.symm.trans (h ▸ hfy))
      exact hr y h hn' (by simpa only [hfy,mul_zero,add_zero] using he)
    exact hq ⟨y,hy,(div_eq_iff hfy).mpr (by linarith)⟩

theorem encode (hu : U.Finite) :
    ∃ (g : ℂ → ℤ) (r : ℂ →+ ℝ), InjOn g U ∧ ∀ x ∈ U, (g x : ℝ) = r x := by
  classical
  obtain ⟨f,hf⟩ := separate_nonzero (hu.sub hu)
  have hi : InjOn f U := by
    intro x hx y hy e
    by_contra hne
    apply hf _ (sub_mem_sub hx hy) (sub_ne_zero.mpr hne)
    rw [map_sub,e,sub_self]
  letI := hu.fintype
  let t (x : ↥U) := (f x.val : ℝ)
  obtain ⟨Q,hQ,ht⟩ := Rationalize.common_den t
  choose a ha using fun x => ht x ((Rationalize.rat_mem t x).mpr ⟨f x.val,rfl⟩)
  let r : ℂ →+ ℝ := {
    toFun := fun z => (Q:ℝ)*(f z : ℝ)
    map_zero' := by simp
    map_add' := fun _ _ => by rw [map_add,Rat.cast_add,mul_add] }
  let g : ℂ → ℤ := fun x => if h : x ∈ U then a ⟨x,h⟩ else 0
  have eg (x) (hx : x ∈ U) : (g x : ℝ) = r x := by
    simp only [g,dif_pos hx]
    exact (ha ⟨x,hx⟩).symm
  refine ⟨g,r,?_,eg⟩
  intro x hx y hy eq
  have he := (eg x hx).symm.trans ((congrArg (fun m : ℤ => (m:ℝ)) eq).trans (eg y hy))
  exact hi hx hy (Rat.cast_injective (α := ℝ)
    (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hQ.ne' : (Q:ℝ) ≠ 0) he))

theorem measurable_code (hu : U.Finite) (g : ℂ → ℤ) {F : ℝ → ℂ}
    (hf : Measurable F) (hr : ∀ x, F x ∈ U) : Measurable (fun x => g (F x)) := by
  letI := hu.fintype
  exact (measurable_of_countable (fun z : ↥U => g z.val)).comp
    (hf.subtype_mk (h := hr))

end PlanarTiling.Frequency
