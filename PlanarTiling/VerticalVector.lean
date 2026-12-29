import PlanarTiling.FlatLabels

/-! The moment argument for aperiodic arrays carried by finitely many
cosets of one lattice. No periodicity is assumed on the centers. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function Corner Metric
open scoped Pointwise
variable {Λ : Region} {u v : Plane}

theorem lattice_test (hc : Covers starTile Λ) (h : CosetCover Λ u v)
    (q : Plane →+ ℝ) (hu : q u = 0) (hv : q v = 0) (φ : ℝ → ℝ) :
    ∑ i : RectIndex, diff (fun x => φ (q x)) i = 0 := by
  let g := q.comp back
  have hg (x : Plane) : g (proj 0 0 x) = q x := rfl
  have hz := test_reflected (q := g) star_admissible hc h hu hv (reflected_corners hc) φ
  rw [signedCorners,map_sum] at hz
  exact (Finset.sum_congr rfl fun i _ => (test_four q g hg φ i).symm).trans hz

theorem lattice_vertical (hc : Covers starTile Λ) (hd : det u v ≠ 0) (h : CosetCover Λ u v) :
    ∃ t : ℝ, 0 < t ∧ (0,t) ∈ lattice u v := by
  apply vertical_lattice_of_labels hd
  intro ρ hu hv
  have he : TestZero ρ := lattice_test hc h (graph ρ) hu hv
  exact ⟨square_moment he,cubic_moment he⟩

theorem lattice_locFinite (hd : det u v ≠ 0) : LocFinite (lattice u v) := by
  intro W hw
  have hc : Continuous (coords u v) := by
    unfold coords det
    fun_prop
  have hi := hw.isCompact_closure.image hc
  obtain ⟨A,hA⟩ := (isBounded_iff_subset_ball (0:ℝ)).mp (hi.image continuous_fst).isBounded
  obtain ⟨B,hB⟩ := (isBounded_iff_subset_ball (0:ℝ)).mp (hi.image continuous_snd).isBounded
  let box := (Icc ⌊-A⌋ ⌊A⌋) ×ˢ (Icc ⌊-B⌋ ⌊B⌋)
  have hb : box.Finite := (finite_Icc _ _).prod (finite_Icc _ _)
  refine (hb.image (fun p => p.1 • u + p.2 • v)).subset ?_
  rintro _ ⟨⟨a,b,rfl⟩,hx⟩
  have he : ((a:ℝ),(b:ℝ)) ∈ coords u v '' closure W := by
    refine ⟨_,?_,coords_frame hd ((a:ℝ),(b:ℝ))⟩
    simpa only [frame,Int.cast_smul_eq_zsmul] using (subset_closure (s := W) hx)
  have ha : (a:ℝ) ∈ ball (0:ℝ) A := hA (mem_image_of_mem _ he)
  have hh : (b:ℝ) ∈ ball (0:ℝ) B := hB (mem_image_of_mem _ he)
  rw [mem_ball,Real.dist_eq,sub_zero,abs_lt] at ha hh
  refine ⟨(a,b),⟨?_,?_⟩,rfl⟩
  · simpa only [Int.floor_intCast] using
      And.intro (Int.floor_mono ha.1.le) (Int.floor_mono ha.2.le)
  · simpa only [Int.floor_intCast] using
      And.intro (Int.floor_mono hh.1.le) (Int.floor_mono hh.2.le)

theorem coset_saturation (hd : det u v ≠ 0) (h : CosetCover Λ u v) :
    LocFinite (Λ - lattice u v) := by
  obtain ⟨R,hr,hR⟩ := h
  apply ((lattice_locFinite hd).add_finite hr).mono
  rintro _ ⟨x,hx,y,hy,rfl⟩
  obtain ⟨z,hz,he⟩ := hR x hx
  exact ⟨x-z-y,(spanL u v).sub_mem he hy,z,hz,by change x-z-y+z = x-y; abel⟩

end PlanarTiling.Shift
