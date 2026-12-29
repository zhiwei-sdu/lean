import PlanarTiling.GeneralSeparation

/-! Polynomial version of Lemma A.1, including nonvanishing in the
polynomial ring. Nonvanishing here does not refer to the evaluated action. -/
noncomputable section
namespace PlanarTiling.Distribution
open Function Coordinates
variable {U : Region} {b : Plane} {T : Dual U}
    {I : Type} [Fintype I] {F : I → Dual U} {h : ℕ → I → Plane}
attribute [local instance] actionModule action_tower

theorem symbol_nonzero {p : Factor} (hp : p.1 ≠ 0) : symbol p ≠ 0 := by
  intro he
  have h (a b : ℂ) : -((p.1.1:ℂ)*a + (p.1.2:ℂ)*b) - p.2 = 0 := by
    have e := congrArg (evalAt a b) he
    simpa only [symbol,Flat.Form,map_sub,map_neg,map_add,map_smul,evalAt_first,evalAt_second,
      smul_eq_mul,AlgHom.commutes,Algebra.algebraMap_self,map_zero] using e
  have h₀ : p.2 = 0 := by simpa using h 0 0
  have hx : p.1.1 = 0 := by simpa [h₀] using h 1 0
  have hy : p.1.2 = 0 := by simpa [h₀] using h 0 1
  exact hp (Prod.ext hx hy)

theorem symbols_nonzero {l : List Factor} (hl : AdmissibleList l) : symbols l ≠ 0 := by
  induction l with
  | nil => exact one_ne_zero
  | cons p l ih =>
    rw [symbols]
    exact mul_ne_zero (symbol_nonzero (hl p List.mem_cons_self))
      (ih (fun a h => hl a (List.mem_cons_of_mem _ h)))

theorem lemmaA1_polynomial (ho : IsOpen U) (hr : ∀ i, Regular (F i)) (hs : Shrink h)
    (hd : ∀ n, Injective (h n)) (he : LocalZero F h) :
    ∃ q ∈ allowed, q ≠ 0 ∧ ∀ i, action U q (F i) = 0 := by
  obtain ⟨l,hl,hz⟩ := lemmaA1 ho hr hs hd he
  exact ⟨symbols l,⟨l,hl,rfl⟩,symbols_nonzero hl,
    fun i => (symbols_smul l (F i)).trans (hz i)⟩

end PlanarTiling.Distribution
