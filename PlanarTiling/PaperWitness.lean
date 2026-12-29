import PlanarTiling.FiniteRows
import PlanarTiling.TableLemma
import PlanarTiling.LiftTablePresentation
import PlanarTiling.CompactNoFull

/-!
# The manuscript's 420-rectangle witness

This joins the two finite tables, the exact half-open covering,
the explicit two-lattice representation and the obstruction for
arbitrary complements. No external finite certificate is an input.
-/
noncomputable section
namespace PlanarTiling.Paper
open CompactMasks Table.FiniteModel

/-- Lemma 2.1 in finite coordinates. Both rows use a single set of triples. -/
theorem lemma21 : ∃ D : Finset Triple, Partitions D :=
  ⟨entries Table.Entry, finite_partitions Table.lemma21⟩

/-- Explicit tiling centers constructed in Section 2. -/
def tilingSet420 : Region := LiftTable.centers Table.Entry

theorem pointwise420 (x : Plane) : ∃! a, a ∈ tilingSet420 ∧ x-a ∈ paperTile :=
  LiftTable.pointwise Table.lemma21 x

theorem cover420 : Covers paperTile tilingSet420 :=
  LiftTable.covers Table.lemma21

theorem tile420 : Tile paperTile :=
  ⟨paper_admissible,tilingSet420,cover420⟩

/-- Exactly two lattices occur in the explicit presentation. -/
theorem two_lattices420 : ∃ P : Presentation, P.Realizes tilingSet420 ∧ P.Two :=
  LiftTable.two_lattices Table.lemma21

/-- A statement specifically about the manuscript's region.
The displayed family has 420 nondegenerate half-open rectangles. -/
theorem witness420 :
    (∃ B : Fin 420 → Box, paperTile = ⋃ i, (B i).region) ∧
      SharpExample paperTile ∧ ∀ Λ, Covers paperTile Λ → ¬ FLC Λ :=
  ⟨rectangles420,
    ⟨paper_admissible,geometry.1,paper_area,⟨tilingSet420,cover420,two_lattices420⟩,
      fun _ hc => no_full hc⟩,fun _ hc => corollary33 hc⟩

end PlanarTiling.Paper
