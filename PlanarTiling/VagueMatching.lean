import PlanarTiling.VagueSystems

/-! On complements of a single tile, convergence against all tests
is equivalent to the existence of a matching exhausting every compact
window. The matching can be chosen before passing to any subsequence. -/
noncomputable section
namespace PlanarTiling.Vague
open Set Function Metric Filter Topology MeasureTheory Shift Sites
open scoped Pointwise
variable {A B Ω : Region} {p q : Plane} {r : ℝ}
variable {f g : Config} {X : Type*} {l : Filter X} {C : X → Region}
  {m : X → ↥A → Plane} {u : Ultrafilter X}

theorem along_ultrafilters {P : X → Prop}
    (h : ∀ u : Ultrafilter X, (u : Filter X) ≤ l → ∀ᶠ i in (u : Filter X), P i) :
    ∀ᶠ i in l, P i := by
  have ht : Tendsto id l (𝓟 {i | P i}) :=
    (tendsto_iff_ultrafilter _ _ _).mpr fun u hu => tendsto_principal.mpr (h u hu)
  exact tendsto_principal.mp ht

theorem tracks_ultra (h : ∀ u : Ultrafilter X, (u : Filter X) ≤ l →
    Tracks (u : Filter X) A C m) : Tracks l A C m :=
  ⟨fun a => along_ultrafilters fun u hu => (h u hu).mem a,
    fun a => (tendsto_iff_ultrafilter _ _ _).mpr fun u hu => (h u hu).near a,
    fun W hW => along_ultrafilters fun u hu => (h u hu).exhaust W hW⟩

theorem tracks_congr {m' : X → ↥A → Plane} (h : Tracks l A C m)
    (hl : LocFinite A) (he : ∀ a : ↥A, ∀ᶠ i in l, m i a = m' i a) : Tracks l A C m' := by
  refine ⟨fun a => ?_,fun a => (h.near a).congr' (he a),?_⟩
  · filter_upwards [h.mem a,he a] with i hi eq
    rwa [← eq]
  intro W hw
  have hf : {a : ↥A | a.val ∈ W}.Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    apply (hl _ hw.isBounded).subset
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨a.property,ha⟩
  have hh : ∀ᶠ i in l, ∀ a : ↥A, a.val ∈ W → m i a = m' i a :=
    hf.eventually_all.mpr fun a _ => he a
  filter_upwards [h.exhaust W hw,hh] with i hi hi' p hp hp'
  obtain ⟨a,ha,hp''⟩ := hi p hp hp'
  exact ⟨a,ha,(hi' _ ha).symm.trans hp''⟩

theorem matches_of_vague (ha : Admissible Ω) (hA : Covers Ω A)
    (hc : ∀ᶠ i in l, Covers Ω (C i)) (h : Tendsto (fun i => count (C i)) l (𝓝 (count A))) :
    ∃ m, Tracks l A C m := by
  classical
  obtain ⟨δ,hδ,hg⟩ := uniform_gap ha
  have he (i : X) (a : ↥A) : ∃ x, ∀ y ∈ C i, Covers Ω (C i) →
      dist y a.val < δ/2 → x = y := by
    by_cases hy : ∃ y ∈ C i, dist y a.val < δ/2
    · obtain ⟨y,hy,hd⟩ := hy
      refine ⟨y,fun z hz h' hd' => by_contra fun hn => ?_⟩
      linarith [hg _ h' _ hy _ hz hn,dist_triangle_right y z a.val]
    exact ⟨0,fun y h' _ hd => (hy ⟨y,h',hd⟩).elim⟩
  choose m hm using he
  refine ⟨m,tracks_ultra fun u hu => ?_⟩
  have hC := hc.filter_mono hu
  have he' := tendsto_nhds_unique (count_limit ha hC) (h.mono_left hu)
  have ha' := (compact_tilings ha hC).1
  have eq := count_injective (ha'.locFinite ha) (hA.locFinite ha) he'
  obtain ⟨m',hm'⟩ : ∃ m', Tracks (u : Filter X) A C m' := by
    rw [← eq]
    exact limit_tracks ha hC
  refine tracks_congr hm' (hA.locFinite ha) fun a => ?_
  filter_upwards [hm'.mem a,hC,(hm'.near a).eventually
    (ball_mem_nhds a.val (half_pos hδ))] with i hi hh hd
  exact (hm i a _ hi hh hd).symm

theorem vague_iff_tracks (ha : Admissible Ω) (hA : Covers Ω A)
    (hc : ∀ᶠ i in l, Covers Ω (C i)) :
    Tendsto (fun i => count (C i)) l (𝓝 (count A)) ↔ ∃ m, Tracks l A C m :=
  ⟨matches_of_vague ha hA hc,fun ⟨_,h⟩ => matched_count h (hA.locFinite ha)⟩

end PlanarTiling.Vague
