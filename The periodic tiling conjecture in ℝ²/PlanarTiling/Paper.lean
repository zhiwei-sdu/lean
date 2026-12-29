import PlanarTiling.CoordinateForms
import PlanarTiling.MainTheorems
import PlanarTiling.PaperWitness

/-!
# The periodic tiling conjecture in ℝ²

Entry points for the two theorem statements in the Li–Zhang manuscript.
Theorem 1 uses the manuscript's 420-rectangle region. The construction
and obstruction are combined in `PaperWitness`.
-/
noncomputable section
namespace PlanarTiling.Paper
open Set MeasureTheory

/-- Theorem 1 (`thm:sharp`). The universal quantifier ranges over every
tiling set of the same region, even if the original tiling set is discarded. -/
theorem theorem1 :
    ∃ E : Region, RectangleUnion E ∧ Tile E ∧
      ∀ Λ, Covers E Λ → ¬ Full Λ := by
  obtain ⟨_,⟨_,hr,_,_,hbad⟩,_⟩ := witness420
  exact ⟨CompactMasks.paperTile,hr,tile420,hbad⟩

/-- Theorem 2 (`thm:structure`). One and the same new tiling has a
nonzero period and the asserted disjoint coset decomposition.
The finite index set S consists of the actual lattices. -/
theorem theorem2 (E : Region) (ht : Tile E) :
    ∃ (Γ : Region) (e : Change) (t a : ℝ) (S : Set Region) (D : Region → Region),
      Covers E Γ ∧ HasPeriod Γ ∧ OrthogonalMap e ∧ Covers (e '' E) (e '' Γ) ∧
        AxisForm (e '' Γ) t a S D := by
  obtain ⟨Γ,hc,P,hP⟩ := theoremA E ht
  obtain ⟨e,t,a,he,hv,hw,hu,hd⟩ := P.orthogonal_axes
  exact ⟨Γ,e,t,a,_,_,hc,hP.hasPeriod,he,e.covers hc,hP.axes hv hw hu hd⟩

/-- Theorem 1 using the a.e. indicator sum and invariance under an
entire lattice, so neither convention is implicit. -/
theorem theorem1_sum :
    ∃ E : Region, RectangleUnion E ∧ Admissible E ∧
      (∃ Λ : Region, Λ.Countable ∧ ∀ᵐ x ∂volume, multiplicity E Λ x = 1) ∧
      ∀ Γ : Region, Γ.Countable → (∀ᵐ x ∂volume, multiplicity E Γ x = 1) →
        ¬ ∃ u v : Plane, det u v ≠ 0 ∧ ∀ p ∈ lattice u v, Period Γ p := by
  obtain ⟨E,hr,⟨ha,Λ,hΛ⟩,hbad⟩ := theorem1
  refine ⟨E,hr,ha,⟨Λ,(covers_iff_sum _ _).mp hΛ⟩,?_⟩
  intro Γ hΓ hsum hfull
  exact hbad Γ ((covers_iff_sum _ _).mpr ⟨hΓ,hsum⟩) ((full_iff_lattice Γ).mpr hfull)

/-- Theorem 2 starting from the original tiling equation. Γ may differ
from Λ. The coordinate map e acts simultaneously on E and Γ. -/
theorem theorem2_sum {E Λ : Region} (hb : Bornology.IsBounded E)
    (hm : NullMeasurableSet E volume) (hp : 0 < volume E) (hc : Λ.Countable)
    (hs : ∀ᵐ x ∂volume, multiplicity E Λ x = 1) :
    ∃ (Γ : Region) (e : Change) (t a : ℝ) (S : Set Region) (D : Region → Region),
      Γ.Countable ∧ (∀ᵐ x ∂volume, multiplicity E Γ x = 1) ∧ HasPeriod Γ ∧
        OrthogonalMap e ∧ Covers (e '' E) (e '' Γ) ∧ AxisForm (e '' Γ) t a S D := by
  obtain ⟨Γ,e,t,a,S,D,hΓ,hrest⟩ :=
    theorem2 E ⟨⟨hb,hm,hp⟩,Λ,(covers_iff_sum _ _).mpr ⟨hc,hs⟩⟩
  exact ⟨Γ,e,t,a,S,D,hΓ.1,((covers_iff_sum _ _).mp hΓ).2,hrest⟩

end PlanarTiling.Paper
