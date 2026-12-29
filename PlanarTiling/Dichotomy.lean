import PlanarTiling.Occupied

/-! The geometric alternative, retaining the shortest product in
the lattice case. -/
noncomputable section
namespace PlanarTiling.Shift
open Function
variable {f : Config} {s : Finset Plane} {v : Plane → Plane}

def Structured (f : Config) : Prop :=
  (∃ u, u ≠ 0 ∧ Invariant f u) ∨
  ∃ U V, det U V ≠ 0 ∧ CosetCover (support f) U V ∧
    ∃ s v, Shortest f s v ∧ (∀ i ∈ s, v i ∈ lattice U V) ∧
      ∀ i ∈ s, ∀ j ∈ s, j ≠ i → det (v i) (v j) ≠ 0

theorem Shortest.dichotomy (h : Shortest f s v) (hf : f ≠ 0) (hb : Limited f)
    (hl : FLC (support f)) (hw : WideFactors f s v) : Structured f := by
  by_cases hr : ∀ i ∈ s, ∃ j ∈ s, j ≠ i
  · obtain ⟨i,hi⟩ := h.nonempty hf
    obtain ⟨j,hj,hne⟩ := hr i hi
    obtain ⟨U,V,hd,hv⟩ := h.lattice_steps hb hl hw hi hj hne
    refine Or.inr ⟨U,V,hd,collect_cosets h.kill hv ?_,s,v,h,hv,
      fun _ hi' _ hj' hn => h.independent hb hl hi' hj' hn⟩
    intro k hk
    obtain ⟨l,hl',hn⟩ := hr k hk
    exact (h.cover hb hl hk hl' hn).enlarge (hv _ hk) (hv _ hl')
  · push Not at hr
    obtain ⟨i,hi,h1⟩ := hr
    have he : s.erase i = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr ?_
      intro j hj
      exact (Finset.mem_erase.mp hj).1 (h1 j (Finset.mem_erase.mp hj).2)
    have hp := h.invariant hi
    rw [he,piece_empty] at hp
    exact Or.inl ⟨v i,h.nz i hi,hp⟩

end PlanarTiling.Shift
