import PlanarTiling.AdmissibleSymbols
import PlanarTiling.RealDirections
import PlanarTiling.FaithfulDomain
import PlanarTiling.ModelSeparation

/-! On a pure polynomial image surviving the admissible operators,
the quotient by the annihilator supplies precisely the separating maps
required by the argument for arbitrary scales. -/
noncomputable section
namespace PlanarTiling.Distribution
open Function Coordinates
variable {U : Region} {b : Plane} {T : Dual U}
    {I : Type} [Fintype I] {F : I → Dual U} {h : ℕ → I → Plane}
attribute [local instance] actionModule action_tower
open ScalarAction
variable {V : Type} [AddCommGroup V] [Module R V] [Module ℂ V] [IsScalarTower ℂ R V]

def realize (ι : V →ₗ[R] Dual U) (hi : Injective ι) (hr : ∀ a, Regular (ι a)) :
    Model U V where
  val := ι.restrictScalars ℂ
  inj := hi
  regular := hr
  op b := (ScalarAction.times V (Flat.Form x₁ x₂ b)).restrictScalars ℂ
  intertwine := by
    intro b a
    change ι (Flat.Form x₁ x₂ b • a) = gen U b (ι a)
    rw [map_smul,action_form]

omit [Module ℂ V] [IsScalarTower ℂ R V] in
theorem quotient_directions (hp : Pure R V) (hs : Active allowed V (1:R)) :
    let π := Ideal.Quotient.mkₐ ℂ (ann R V)
    Flat.Detects (π x₁) (π x₂) := by
  haveI := hp.prime hs
  apply Coordinates.detects (Ideal.Quotient.mkₐ_surjective ℂ (ann R V))
  intro b hb z e
  have he := symbol_detect _ _ _ e
  rw [Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem] at he
  exact hs.avoids (symbol_mem hb _) he

theorem quotient_compatible (ι : V →ₗ[R] Dual U) (hi : Injective ι)
    (hr : ∀ a, Regular (ι a)) (g : V →ₗ[R] (R ⧸ ann R V)) :
    let π := Ideal.Quotient.mkₐ ℂ (ann R V)
    Compatible (realize ι hi hr) (π x₁) (π x₂) (g.restrictScalars ℂ) := by
  intro π b a
  change g (Flat.Form x₁ x₂ b • a) = Flat.Form (π x₁) (π x₂) b * g a
  rw [map_smul]
  change π (Flat.Form x₁ x₂ b) * g a = _
  rw [Flat.Form,map_add,map_smul,map_smul]
  rfl

theorem pure_zero [IsNoetherian R V] (ι : V →ₗ[R] Dual U) (hi : Injective ι)
    (hr : ∀ a, Regular (ι a)) (hp : Pure R V) (hs : Active allowed V (1:R))
    (ho : IsOpen U) (hh : Shrink h) (hd : ∀ n, Injective (h n)) {G : I → V}
    (he : LocalZero (fun i => ι (G i)) h) : ∀ i, G i = 0 := by
  haveI := hp.prime hs
  let π := Ideal.Quotient.mkₐ ℂ (ann R V)
  have ht : Probes (realize ι hi hr) (π x₁) (π x₂) := by
    refine ⟨quotient_directions hp hs,fun v hv => ?_⟩
    obtain ⟨g,hg⟩ := hp.coordinate hs hv
    exact ⟨g.restrictScalars ℂ,quotient_compatible ι hi hr g,hg⟩
  exact ht.zero ho hh hd (F := G) he

end PlanarTiling.Distribution
