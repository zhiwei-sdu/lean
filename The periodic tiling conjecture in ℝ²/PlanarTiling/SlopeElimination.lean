import PlanarTiling.SlopePencil

/-! If the outputs of all differentiated first-order expressions are
flat, then so are the original coefficients. -/
noncomputable section
namespace PlanarTiling.Flat
open Function Module Asymptotics Filter Topology
variable {δ : SeqR} {a b c : SeqC}
variable {A : Type} [CommRing A] [Algebra ℂ A] {X Y r : A} {D : Derivation ℂ A A}
    {s : ℕ → Plane} {E : Submodule ℂ A} {u : ℕ → E}
variable [IsDomain A] [FiniteDimensional ℂ E]

theorem slope_elimination (hd : Scale δ) (hs : Tendsto s L (𝓝 0)) (ho : δ =O[L] s)
    (ht : Detects X Y) (hr : r ≠ 0)
    (he : ∀ (d : Derivation ℂ A A) (f : A →ₗ[ℂ] ℂ),
      classOf δ (fun n => f (shifted r X Y d (s n) (u n))) = 0) :
    record δ u = 0 := by
  obtain ⟨ha,hb⟩ := coord_tiny hs
  obtain ⟨d,hx⟩ := ht.first
  have hi := times_inj E (mul_ne_zero hr hx)
  have h₁ := make_relation (he d)
  by_cases hz : ∃ z : ℂ, ∀ D : Derivation ℂ A A, D Y = z • D X
  · obtain ⟨z,hz⟩ := hz
    refine h₁.dependent hd ha hb hi (z := z) ?_ (slope_scale ho (ht.nonreal hz))
    rw [hz d,times_scale]
  apply independent hd ha hb (slope_scale ho (by simp : Complex.I.im ≠ 0))
    ⟨_,_,_,h₁,hi⟩
  intro z
  obtain ⟨D,hD⟩ := not_forall.mp (show ¬∀ D : Derivation ℂ A A,
    D Y = (-z) • D X from fun h => hz ⟨-z,h⟩)
  refine ⟨_,_,_,make_relation (he D),?_⟩
  rw [times_sum]
  apply times_inj E (mul_ne_zero hr _)
  rw [neg_smul] at hD
  exact fun h => hD (eq_neg_of_add_eq_zero_left h)

theorem flat_form (hd : Scale δ) (hs : Tendsto s L (𝓝 0)) (ho : δ =O[L] s)
    (ht : Detects X Y) (hr : r ≠ 0)
    (he : ∀ (d : Derivation ℂ A A) (f : A →ₗ[ℂ] ℂ),
      classOf δ (fun n => f (shifted r X Y d (s n) (u n))) = 0) (g : A →ₗ[ℂ] ℂ) :
    classOf δ (fun n => g (u n)) = 0 :=
  LinearMap.congr_fun (slope_elimination hd hs ho ht hr he) (g.comp E.subtype)

end PlanarTiling.Flat
