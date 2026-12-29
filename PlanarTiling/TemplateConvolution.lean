import PlanarTiling.OneIrrationalCut
import Mathlib.MeasureTheory.Group.Convolution

/-! The identity in (3.1) in the notation of the measure theory library. -/
noncomputable section
namespace PlanarTiling.Splice
open Set MeasureTheory Function Corner Masks Cycle
variable {Λ : Region} {u v : Plane} {ι κ : Type}

theorem eq31 (hc : Covers starTile Λ) (hd : det u v ≠ 0)
    (hu : Period Λ u) (hv : Period Λ v) :
    centreMeasure Λ u v ∗ (planarColumns false).map (proj u v) =
      centreMeasure Λ u v ∗ (planarColumns true).map (proj u v) :=
  (lemma32 hc hd hu hv).2.2.1

end PlanarTiling.Splice
