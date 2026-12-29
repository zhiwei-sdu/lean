import PlanarTiling.RowWitness

/-! One finite list of coefficients and one finite list of witnesses
work for every subsystem of a given finite row library. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory
open scoped Pointwise
variable {I : Type} [Fintype I] {K : Type} [Field K]
open scoped Classical

theorem transfer_library (T : Set (I → ℂ)) (hT : T.Finite) (i : I) :
    ∃ (S : Set ℂ) (A : Set (I → ℂ)), S.Finite ∧ A.Finite ∧
      ∀ R : Subalgebra ℤ ℂ, S ⊆ R → ∀ (L : Type) [Field L] (φ : R →+* L),
      ∀ P ⊆ T, (∃ a, Solves (red φ) P i a) → ∃ a ∈ A, Solves id P i a := by
  let V := ↥(𝒫 T)
  letI : Finite V := hT.powerset.to_subtype
  choose s hs ht using fun p : V => scalar_witness p.val (hT.subset p.property) i
  have hex (p : V) : ∃ a, (∃ b, Solves id p.val i b) → Solves id p.val i a := by
    by_cases h : ∃ b, Solves id p.val i b
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose a ha using hex
  refine ⟨⋃ p, s p,range a,finite_iUnion hs,finite_range _,?_⟩
  intro R hR L _ φ P hP hp
  let p : V := ⟨P,hP⟩
  exact ⟨a p,mem_range_self p,ha p (ht p R ((subset_iUnion s p).trans hR) L φ hp)⟩

theorem transfer_rows (T : Set (I → ℂ)) (hT : T.Finite) (i : I) :
    ∃ (S : Set ℂ) (A : Set (I → ℂ)), S.Finite ∧ A.Finite ∧
      ∀ R : Subalgebra ℤ ℂ, S ⊆ R → ∀ (L : Type) [Field L] (φ : R →+* L),
      ∀ (W : Set ℝ) (u : ℝ → I → ℂ), (∀ x ∈ W, u x ∈ T) →
      ∀ b : I → L, b i ≠ 0 →
        (∀ᵐ x ∂volume, x ∈ W → ∑ j, red φ (u x j) * b j = 0) →
        ∃ a ∈ A, a i ≠ 0 ∧ ∀ᵐ x ∂volume, x ∈ W → ∑ j, u x j * a j = 0 := by
  obtain ⟨S,A,hs,ha,ht⟩ := transfer_library T hT i
  refine ⟨S,A,hs,ha,?_⟩
  intro R hR L _ φ W u hu b hb he
  let P := {r ∈ T | ∑ j, red φ (r j) * b j = 0}
  obtain ⟨a,hA,hi,hz⟩ := ht R hR L φ P (sep_subset _ _) ⟨b,hb,fun _ hr => hr.2⟩
  exact ⟨a,hA,hi,he.mono fun x hx h => hz _ ⟨hu x h,hx h⟩⟩

end PlanarTiling.Frequency
