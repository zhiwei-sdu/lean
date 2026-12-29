import PlanarTiling.Paper420
import PlanarTiling.GeneralPaper
import PlanarTiling.CompactNoFull
import PlanarTiling.LiftTableCover
import PlanarTiling.Paper
import PlanarTiling.TorsionClasses
import PlanarTiling.PaperDecomposition
import PlanarTiling.PaperFixedRegion
import PlanarTiling.CompactEndpoints
import PlanarTiling.Area
import PlanarTiling.Rectangles
import PlanarTiling.Assembly
import PlanarTiling.Example
import PlanarTiling.CornerAlgebra
import PlanarTiling.Rank
import PlanarTiling.Fundamental
import PlanarTiling.StarCorners
import PlanarTiling.Quotient

import PlanarTiling.Sharp
import PlanarTiling.Delone
import PlanarTiling.Averages
import PlanarTiling.Orbit
import PlanarTiling.StarRates
import PlanarTiling.Products
import PlanarTiling.StarGraph
import PlanarTiling.GraphPeriods
import PlanarTiling.PeriodicRegion
import PlanarTiling.BorelTile
import PlanarTiling.ExactAlignment
import PlanarTiling.ForceSplit
import PlanarTiling.ProjectionPeriod

import PlanarTiling.ClassMinimum
import PlanarTiling.SeparationPolynomial
import PlanarTiling.MatchingBijection
import PlanarTiling.VerticalSplitting
import PlanarTiling.ModelSeparation
import PlanarTiling.TwoDistributions
import PlanarTiling.HomotheticSeparation
import PlanarTiling.MeasureRecovery
import PlanarTiling.IntegralCosets
import PlanarTiling.RecoverSupport
import PlanarTiling.NullCosets
import PlanarTiling.EssentialKernel
import PlanarTiling.PrimeResidue
import PlanarTiling.TemplateConvolution
import PlanarTiling.CarrierSeparation
import PlanarTiling.PeriodicAE
import PlanarTiling.VagueMinimal
import PlanarTiling.AffineVertices

/-! See PlanarTiling.Paper for Theorems 1 and 2. The additional
reductions and consequences below use the earlier library's names.
In particular, starTile differs from CompactMasks.paperTile. -/
namespace PlanarTiling
open Construction

/-- The geometric hypothesis is as strong as the nonperiodicity assertion. -/
theorem reduction_iff (Ω : Region) : GeometricReduction Ω ↔
    ∀ Λ, Covers Ω Λ → ¬ Full Λ :=
  ⟨no_full_of_reduction, fun h Λ hc hf => (h Λ hc hf).elim⟩

/-- The decomposition criterion is equivalent to Theorem A. -/
theorem decomposition_iff : Decomposition ↔ TheoremA := by
  refine ⟨A_of_decomposition,?_⟩
  intro h Ω ht
  obtain ⟨Λ,hc,P,hi,rfl⟩ := h Ω ht
  let p : Pieces := {
    n := P.n, positive := P.positive, dir := P.u, w := P.w,
    orthogonal := P.orthogonal, independent := P.independent,
    t := fun _ => 1, tpos := fun _ => one_pos, offset := P.offset, shift := P.shear }
  have e : p.point = P.point := by
    funext q
    simp [p,Pieces.point,Presentation.point,Presentation.other]
  refine ⟨p,e.symm ▸ hc,e.symm ▸ hi,?_⟩
  intro i j
  exact ⟨1,1,by simp [p],rfl⟩

theorem tile_of_lemma51 (cover : Lemma51) : Tile starTile := by
  obtain ⟨a,_,hc⟩ := covers_of_lemma51 cover
  exact ⟨star_admissible,centers a,hc⟩

theorem star_tiles : Tile starTile := tile_of_lemma51 lemma51

/-- The explicit example supplies the existential part of Theorem B
even with pointwise exact coverage and period rank one. -/
theorem star_witness :
    Admissible starTile ∧ RectangleUnion starTile ∧
    MeasureTheory.volume starTile = 1 / 105 ∧
    ∃ Λ, Covers starTile Λ ∧ (∀ x : Plane, ∃! a, a ∈ Λ ∧ x-a ∈ starTile) ∧
      (∃ P : Presentation, P.Realizes Λ ∧ P.Two) ∧ ¬ Full Λ ∧ periodRank Λ = 1 := by
  obtain ⟨Λ,hc,hp,hf,hr⟩ := rank_one_example
  exact ⟨star_admissible,star_rectangles,star_area,Λ,hc,
    at_every_point star_admissible star_rectangles hc,hp,hf,hr⟩

theorem main_of_reductions (parts : Decomposition) :
    TheoremA ∧ TheoremB ∧ Problem209 ∧ ¬ Problem184 ∧ IsLeast bestRanks 1 := by
  have a := A_of_decomposition parts
  have b := theoremB
  exact ⟨a,b,A_implies_209 a,B_refutes_184 b,sharp_identity a b⟩

/-- Only Borel tiles with no finite-local-complexity complement
enter this intermediate geometric reduction. -/
theorem main_of_borel_stable (h : BorelStable) :
    TheoremA ∧ TheoremB ∧ Problem209 ∧ ¬ Problem184 ∧ IsLeast bestRanks 1 := by
  exact main_of_reductions (decomposition_iff.mpr (A_of_borel_stable h))

/-- This implication is applied with LineMass.projection_period. -/
theorem main_of_projection_period (h : Project.ProjectionPeriod) :
    TheoremA ∧ TheoremB ∧ Problem209 ∧ ¬ Problem184 ∧ IsLeast bestRanks 1 :=
  main_of_reductions (decomposition_iff.mpr (Project.A_of_projection_period h))

theorem decomposition : Decomposition := decomposition_iff.mpr theoremA

theorem manuscript_results :
    TheoremA ∧ TheoremB ∧ Problem209 ∧ ¬ Problem184 ∧ IsLeast bestRanks 1 ∧
      Proposition13 ∧ IsLeast (classCounts starTile) 2 :=
  ⟨theoremA,theoremB,problem209,not_problem184,min_max_rank,proposition13,star_min_classes⟩

end PlanarTiling
