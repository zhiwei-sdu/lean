import PlanarTiling.Plane

/-! When all the cosets use a single lattice, both generators are periods.
Consequently a two-rate presentation without full periodicity uses two
distinct lattices, even if the rates initially just form an upper bound. -/

noncomputable section
open Set
namespace PlanarTiling

theorem Presentation.stable (P : Presentation) (v : Plane)
    (h : ∀ i, v ∈ lattice P.u (P.other i)) (x : Plane) (hx : x ∈ range P.point) :
    x+v ∈ range P.point := by
  obtain ⟨⟨i,a,b⟩,rfl⟩ := hx
  obtain ⟨c,d,hv⟩ := h i
  refine ⟨(i,a+c,b+d), ?_⟩
  rw [hv]
  simp only [point,add_zsmul]
  ac_rfl

theorem Presentation.shared_period (P : Presentation) (v : Plane)
    (h : ∀ i, v ∈ lattice P.u (P.other i)) : Period (range P.point) v := by
  intro x
  refine ⟨P.stable v h x, fun hx => ?_⟩
  have nh : ∀ i, -v ∈ lattice P.u (P.other i) := by
    intro i
    obtain ⟨a,b,eq⟩ := h i
    exact ⟨-a,-b,by rw [eq,neg_zsmul,neg_zsmul]; abel⟩
  simpa using P.stable (-v) nh _ hx

theorem Presentation.two_of_not_full (P : Presentation)
    (v w : Plane) (hr : ∀ i, P.other i = v ∨ P.other i = w)
    (hn : ¬ Full (range P.point)) : P.Two := by
  let f := fun i => lattice P.u (P.other i)
  let i₀ : Fin P.n := ⟨0,P.positive⟩
  have ne : ∃ i, f i ≠ f i₀ := by
    by_contra! h
    apply hn
    refine ⟨P.u, P.other i₀, P.full_rank i₀, P.common, P.shared_period _ ?_⟩
    intro i
    change P.other i₀ ∈ f i
    rw [h i]
    exact ⟨0,1,by simp⟩
  obtain ⟨j,hj⟩ := ne
  have mem (i) : f i = lattice P.u v ∨ f i = lattice P.u w := by
    unfold f
    rcases hr i with hv | hw
    · left; rw [hv]
    · right; rw [hw]
  refine ⟨f j, f i₀, hj, ?_⟩
  ext L
  change L ∈ range f ↔ L ∈ ({f j,f i₀} : Set Region)
  simp only [mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    have a := mem i
    have b := mem i₀
    have c := mem j
    rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c <;> grind
  · rintro (rfl|rfl)
    · exact ⟨j,rfl⟩
    · exact ⟨i₀,rfl⟩

end PlanarTiling
