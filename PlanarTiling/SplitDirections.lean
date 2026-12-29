import PlanarTiling.CrossEdge

/-! Corollary 7.2. Finitely many directions suffice for all
splittings of all complements of the same tile. -/
noncomputable section
namespace PlanarTiling.Sites
open Set Function Metric Filter Topology MeasureTheory
variable {X : Type*} {l : Filter X} {u : Ultrafilter X} {B : X → Region}
    {A Ω : Region} {m : X → ↥A → Plane}

open Ray
variable {p d : Plane} {T : Finset Line}

theorem segment_direction (h : ∀ᶠ t : ℝ in 𝓝 0, ∃ L ∈ T, Line.Contains L (p + t • d)) :
    ∃ L ∈ T, det L.dir d = 0 := by
  by_contra! hn
  have he : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ L : ↥T, ¬ L.val.Contains (p+t • d) := by
    apply eventually_all.mpr
    intro L
    have eq (t : ℝ) : det L.val.dir (p+t • d - L.val.point) =
        det L.val.dir (p-L.val.point) + t*det L.val.dir d := by
      rw [add_sub_right_comm,det_add,det_smul]
    by_cases hz : det L.val.dir (p-L.val.point) = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      unfold Line.Contains
      rw [eq,hz,zero_add]
      exact mul_ne_zero ht (hn L L.property)
    have ht : Tendsto (fun t : ℝ => det L.val.dir (p+t • d - L.val.point))
        (𝓝[≠] 0) (𝓝 (det L.val.dir (p-L.val.point))) := by
      have hc : Continuous (fun t : ℝ => det L.val.dir (p+t • d - L.val.point)) :=
        (continuous_det _).comp
          ((continuous_const.add (continuous_id'.smul continuous_const)).sub continuous_const)
      simpa only [zero_smul,add_zero] using hc.continuousWithinAt
        (x := (0:ℝ)) (s := {(0:ℝ)}ᶜ) |>.tendsto
    exact ht.eventually_ne hz
  obtain ⟨t,ht,L,hL,hp⟩ := (he.and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ht ⟨L,hL⟩ hp

theorem finite_split (ha : Admissible Ω) :
    ∃ D : Finset Plane, (∀ d ∈ D, d ≠ 0) ∧ ∀ d, Splits Ω d → ∃ e ∈ D, det e d = 0 := by
  classical
  obtain ⟨R,hr,hR⟩ := relative_dense ha
  obtain ⟨T,hT⟩ := finite_lines ha (3*R+1)
  refine ⟨T.image Line.dir,?_,?_⟩
  · intro d hd
    obtain ⟨L,_,rfl⟩ := Finset.mem_image.mp hd
    exact L.nz
  rintro d ⟨_,A,hc,c,hm,hs⟩
  obtain ⟨a,b,hne,hb⟩ := crossing_edge (hR A hc) hr hm
  have ht : Tendsto (fun t : ℝ => t • d) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id'.smul (continuous_const (y := d))).tendsto (0:ℝ)
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∃ L ∈ T, Line.Contains L (a.val-b.val + t • d) := by
    filter_upwards [ht.eventually (ball_mem_nhds _ one_pos)] with t h'
    apply hT
    refine ⟨hs.slide_difference hc hne (by rw [det_smul,det_self,mul_zero]),?_⟩
    rw [mem_closedBall,dist_zero_right]
    rw [dist_eq_norm] at hb
    rw [dist_zero_right] at h'
    exact (norm_add_le _ _).trans (add_le_add hb.le h'.le)
  obtain ⟨L,hL,he⟩ := segment_direction h
  exact ⟨L.dir,Finset.mem_image_of_mem _ hL,he⟩

end PlanarTiling.Sites
