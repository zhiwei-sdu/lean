import PlanarTiling.RayChart

/-! Write the transverse coordinates on a selected line as functions
of y plus a slope times its parameter. All volume identities are
pulled back by a nonsingular affine map first. -/
noncomputable section
namespace PlanarTiling.Ray
open Function Filter Set MeasureTheory Metric Topology Shift
variable {I K : Type*} [DecidableEq I] {p : Plane} {s : Finset I}
    {u : I → Plane} {F : K → Config} {i : I}

abbrev Others (s : Finset I) (i : I) := ↥(s.erase i)

def slopes (s : Finset I) (u : I → Plane) (i : I) (j : Others s i) : ℝ :=
  rate (u j.val) (u i)

namespace Chart
variable (C : Chart p s u F)

def profile (i : I) (k : K) (j : Others s i) (y : ℝ) : ℤ :=
  C.Z k j.val (det (u j.val) (u i)*y)

omit [DecidableEq I] in
theorem nz (C : Chart p s u F) (i : I) : u i ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [C.norm]; exact one_ne_zero)

include C in
theorem transverse_other (hi : i ∈ s) (j : Others s i) : det (u j.val) (u i) ≠ 0 :=
  transverse C.simple C.norm (Finset.mem_erase.mp j.property).2 hi
    (Finset.mem_erase.mp j.property).1

include C in
theorem slopes_injective (hi : i ∈ s) : Injective (slopes s u i) := by
  intro j l he
  by_contra hne
  exact distinct_rate (C.nz i) (C.transverse_other hi j) (C.transverse_other hi l)
    (transverse C.simple C.norm (Finset.mem_erase.mp j.property).2
      (Finset.mem_erase.mp l.property).2 (fun h => hne (Subtype.ext h))) he

theorem slice_formula (hi : i ∈ s) (k : K) (t y : ℝ) :
    C.c k + ∑ j ∈ s, C.Z k j (det (u j) (sample p (u i) t y-p)) =
      C.Z k i t + remainder C.c (C.profile i) (slopes s u i) t y k := by
  rw [← Finset.add_sum_erase _ _ hi,sample_transverse (C.nz i),add_left_comm]
  unfold remainder
  congr 2
  rw [← Finset.sum_attach]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (C.Z k j.val) (rate_expression p _ _ (C.transverse_other hi j) t y)

theorem typical_slices (hi : i ∈ s) :
    ∃ r : ℝ, 0 < r ∧ ∀ᵐ t ∂volume, t ∈ ball (0:ℝ) r →
      TypicalLine r (fun t k => C.Z k i t) C.c (C.profile i) (slopes s u i) t := by
  obtain ⟨R,hr,h⟩ := C.valid
  have hc := (sample_cont p (u i)).tendsto (0:Plane)
  have he : sample p (u i) (0:Plane).1 (0:Plane).2 = p := by simp [sample]
  rw [he] at hc
  obtain ⟨r,hp,hs⟩ := Metric.mem_nhds_iff.mp (hc (ball_mem_nhds p hr))
  refine ⟨r,hp,?_⟩
  have h' := (sample_nulls (C.nz i) p).ae h
  filter_upwards [Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) h'] with t ht hx
  filter_upwards [ht] with y hy hy'
  have hs' : (t,y) ∈ ball (0:Plane) r := by
    simpa only [mem_ball,Prod.dist_eq,max_lt_iff,Prod.fst_zero,Prod.snd_zero] using And.intro hx hy'
  obtain ⟨h₁,h₂⟩ := hy (hs hs')
  have eq : (fun k => F k (sample p (u i) t y)) =
      (fun k => C.Z k i t) + remainder C.c (C.profile i) (slopes s u i) t y := by
    funext k
    exact (h₂ k).trans (C.slice_formula hi k t y)
  rw [← eq]
  exact h₁

end Chart
end PlanarTiling.Ray
