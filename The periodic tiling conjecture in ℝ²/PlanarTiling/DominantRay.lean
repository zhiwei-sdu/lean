import PlanarTiling.NullCoordinates

/-! If a single scalar profile has variation points accumulating
at the origin, every colour depends locally on the same transverse
coordinate. -/
noncomputable section
namespace PlanarTiling.Ray
open Set Filter Function Topology MeasureTheory Shift
variable {I K : Type*} {p : Plane} {s : Finset I} {u : I → Plane} {F : K → Config}

def AlongRay (p d : Plane) (F : K → Config) : Prop :=
  ∃ A : K → ℝ → ℤ, NearAE volume p
    (fun x => ∀ k, F k x = A k (det d (x-p)))

namespace Chart
variable [Fintype K] [DecidableEq I] (C : Chart p s u F) {k : K} {i : I}

theorem others_constant (hi : i ∈ s) (ha : Accumulates (C.Z k i)) :
    ∀ l (j : Others s i), ConstantNear volume 0 (C.Z l j.val) := by
  obtain ⟨r,hr,ht⟩ := C.typical_slices hi
  have hm (l) (j : Others s i) : Measurable (C.profile i l j) :=
    (C.hm l j.val).comp (measurable_const.mul measurable_id)
  have hb (l) (j : Others s i) (y) : (C.profile i l j y).natAbs ≤ 1 := C.hb _ _ _
  have h := accumulated_lines hr (C.slopes_injective hi) hm hb
    (fun _ l => C.hb l i _) ht (k := k) ha
  exact fun l j => scale_near (C.transverse_other hi j) (h l j)

theorem dominant (hi : i ∈ s) (ha : Accumulates (C.Z k i)) : AlongRay p (u i) F := by
  choose B hB using fun l j => constantNear_iff.mp (C.others_constant hi ha l j)
  let A := fun l t => C.c l + (C.Z l i t + ∑ j, B l j)
  refine ⟨A,nearAE_iff.mpr ?_⟩
  have he (l) (j : Others s i) :
      ∀ᶠ x in 𝓝 p ⊓ ae volume, C.Z l j.val (det (u j.val) (x-p)) = B l j :=
    (transverse_near (C.nz j.val) p).eventually (hB l j)
  filter_upwards [nearAE_iff.mp C.valid,eventually_all.mpr (fun l => eventually_all.mpr (he l))]
    with x hx hz l
  rw [hx.2 l,← Finset.add_sum_erase _ _ hi,← Finset.sum_attach]
  unfold A
  exact congrArg (fun v => C.c l + (C.Z l i (det (u i) (x-p)) + v))
    (Finset.sum_congr rfl (fun j _ => hz l j))

end Chart
end PlanarTiling.Ray
