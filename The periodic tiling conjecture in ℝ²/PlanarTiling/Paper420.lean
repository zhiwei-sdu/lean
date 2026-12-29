import PlanarTiling.Paper
import PlanarTiling.ClassMinimum

/-! # The explicit witness and the minimum number of commensurability classes -/
noncomputable section
namespace PlanarTiling.Paper420
open Set Function MeasureTheory CompactMasks

/-- Fix the region and the initial centers explicitly. All alternative
countable center sets in the conclusion are quantified independently. -/
theorem example420 :
    (∃ B : Fin 420 → Box, paperTile = ⋃ i, (B i).region) ∧
    Admissible paperTile ∧ volume paperTile = 1/105 ∧
    Paper.tilingSet420.Countable ∧
    (∀ x : Plane, ∃! a, a ∈ Paper.tilingSet420 ∧ x-a ∈ paperTile) ∧
    (∀ Γ : Region, Γ.Countable → (∀ᵐ x ∂volume, multiplicity paperTile Γ x = 1) →
      ¬ ∃ u v : Plane, det u v ≠ 0 ∧ ∀ p ∈ lattice u v, Period Γ p) := by
  refine ⟨Paper.witness420.1, Paper.tile420.1, paper_area, Paper.cover420.1,
    Paper.pointwise420, ?_⟩
  intro Γ hc hsum hper
  exact no_full ((covers_iff_sum _ _).mpr ⟨hc,hsum⟩) ((full_iff_lattice Γ).mpr hper)

/-- Specialize the general common-sublattice argument to paperTile. -/
theorem many_classes420 {n : ℕ} {a u v : Fin n → Plane}
    (hd : ∀ i, det (u i) (v i) ≠ 0) (hc : Covers paperTile (cosets a u v)) :
    2 ≤ (range (fun i => rationalSpan (lattice (u i) (v i)))).ncard := by
  let c := fun i => rationalSpan (lattice (u i) (v i))
  obtain ⟨x,y,⟨hy,_⟩,_⟩ := hc.2.exists
  obtain ⟨j,_⟩ := mem_iUnion.mp hy
  change 1 < (range c).ncard
  rw [one_lt_ncard_iff (finite_range _)]
  by_contra! hn
  exact no_full hc (full_of_commensurable a (hd j)
    (fun i => hn _ _ (mem_range_self i) (mem_range_self j)))

/-- The two-class minimum in Section 3 for this very same region. -/
theorem min_classes420 : IsLeast (classCounts paperTile) 2 := by
  constructor
  · obtain ⟨P,hP,L,K,hn,he⟩ := Paper.two_lattices420
    have hc := Paper.cover420
    rw [← hP.cosets_eq] at hc
    refine ⟨P.n,P.offset,fun _ => P.u,P.other,P.full_rank,hc,le_antisymm ?_
      (many_classes420 P.full_rank hc)⟩
    change (range (rationalSpan ∘ fun i => lattice P.u (P.other i))).ncard ≤ 2
    rw [range_comp,he]
    exact (ncard_image_le (finite_singleton K |>.insert L)).trans (ncard_pair hn).le
  rintro _ ⟨n,a,u,v,hd,hc,rfl⟩
  exact many_classes420 hd hc

end PlanarTiling.Paper420
