import PlanarTiling.MixedOffsets

/-! Near a fixed point, with high probability the translated cube
has the same values at every vertex involving at least two steps.
This assertion is uniform over all nearby base points. -/
noncomputable section
namespace PlanarTiling.Ray
open Function Filter Topology Set MeasureTheory Shift
variable {I : Type*} {s : Finset I} {u : I → Plane} {f : Config}

def bad (p : Plane) (s : Finset I) (u : I → Plane) (f : Config) (a : ℝ) (x : Plane) :
    Set (I → ℝ) :=
  {z ∈ box I a | ∃ T ∈ mixedFaces s,
    f (x+offset u T (z-component u p x)) ≠ f (p+offset u T z)}

theorem mixed_loss [Fintype I] (hs : SimpleRays s u) (hu : ∀ i, ‖u i‖ = 1)
    (hm : Measurable f) (hb : (range f).Finite) (p : Plane) (a : ℝ) :
    Tendsto (fun x => volume (bad p s u f a x)) (𝓝 p) (𝓝 0) := by
  classical
  choose! v hc hz he using fun T ht => correct_offset hs hu p (T := T) ht
  let F := fun T z => f (p+offset u T z)
  have hm' (T) : Measurable (F T) :=
    hm.comp (continuous_const.add (offset_cont u T)).measurable
  have hb' (T) : (range (F T)).Finite :=
    hb.subset (by rintro _ ⟨z,rfl⟩; exact mem_range_self _)
  have hv (T) (ht : T ∈ mixedFaces s) : Tendsto (v T) (𝓝 p) (𝓝 0) :=
    (hz T ht) ▸ (hc T ht).tendsto p
  have hQ : volume (box I a) ≠ ⊤ := by rw [volume_box]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have h := simultaneous_loss (measurePreserving_sub_right volume) (box_meas a) hQ
    (fun T _ => hm' T) (fun T _ => hb' T) hv
  apply h.congr
  intro x
  congr 1
  ext z
  simp only [bad,F,mem_setOf_eq]
  apply and_congr_right
  intro _
  apply exists_congr
  intro T
  exact and_congr_right fun ht => by rw [he T ht]

theorem vertex_match {p x y : Plane} {a : ℝ} {z : I → ℝ}
    (hz : z ∈ box I a) (hx : z ∉ bad p s u f a x) (hy : z ∉ bad p s u f a y)
    (T : Finset I) (ht : T ⊆ s) (hn : 2 ≤ T.card) :
    f (x+offset u T (z-component u p x)) =
      f (y+offset u T (z-component u p y)) := by
  have hT := mixedFaces_iff.mpr ⟨ht,hn⟩
  exact Eq.trans (not_ne_iff.mp (fun h => hx ⟨hz,T,hT,h⟩))
    (not_ne_iff.mp (fun h => hy ⟨hz,T,hT,h⟩)).symm

end PlanarTiling.Ray
