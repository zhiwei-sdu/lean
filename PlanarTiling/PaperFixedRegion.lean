import PlanarTiling.ExactBoard

/-! # Preserving the allowed sites

The fixed-region result below covers the binary target used in the
strip argument. The statement of Lemma 7.1 in the supplied manuscript
does not explicitly assume that the target is binary.
-/
noncomputable section
namespace PlanarTiling.Paper
open Function Set Shift Average

/-- The binary-target case of Lemma 7.1 (`lem:fixedregion`).
Functions on Γ are extended by zero. The conclusion keeps the *same*
set of allowed sites. One may take L to be the standard integer lattice. -/
theorem fixedRegion_binary {E Γ : Region} {G b : Config} {L : AddSubgroup Plane}
    {s : Finset Plane} {v : Plane → Plane} {u w : Plane}
    (ha : Admissible E) (hl : LocFinite Γ) (hΓ : ∀ a ∈ L, Period Γ a)
    (hb : Binary b) (hs : support b ⊆ Γ) (hc : Solves E b G)
    (ht : TargetPeriods L G) (hg : Binary G)
    (hz : Shift.piece b s v = 0) (hv : ∀ i ∈ s, v i ∈ L)
    (hnz : ∀ i ∈ s, v i ≠ 0)
    (hi : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → det (v i) (v j) ≠ 0)
    (hu : u ∈ L) (hw : w ∈ L) (hd : det u w ≠ 0) :
    ∃ b' : Config, Binary b' ∧ support b' ⊆ Γ ∧ Solves E b' G ∧ FullIn L b' := by
  by_cases hn : Γ.Nonempty
  · obtain ⟨C,hC,he,hper,hback⟩ := exact_board ha hn hl hs hc hg ht
    have allowed (a : Plane) (h : a ∈ L) := hper a h (hΓ a h)
    obtain ⟨g,hg',hsub,hsol,hfull⟩ := Board.periodize (C := C) (by rwa [hC])
      hb (by rwa [hC]) he hz (fun i h => allowed _ (hv i h)) hnz hi
      (allowed _ hu) (allowed _ hw) hd hu hw
    rw [hC] at hsub
    exact ⟨g,hg',hsub,hback g hsub hsol,hfull⟩
  have zero (x : Plane) : b x = 0 := by
    by_contra h
    exact hn ⟨x,hs h⟩
  exact ⟨b,hb,hs,hc,u,hu,w,hw,hd,fun x => (zero _).trans (zero x).symm,
    fun x => (zero _).trans (zero x).symm⟩

end PlanarTiling.Paper
