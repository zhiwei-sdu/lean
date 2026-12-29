import PlanarTiling.Shortest

/-! In a shortest product for a bounded FLC configuration, distinct
labels have nonparallel steps. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function
variable {f : Config} {s : Finset Plane} {v : Plane → Plane} {i j : Plane}

theorem replace_factor {w : Plane} (hi : i ∈ s)
    (hp : Invariant (piece f (s.erase i) v) w) :
    piece f s (update v i w) = 0 := by
  rw [← piece_erase f _ hi,update_self]
  have e : piece f (s.erase i) (update v i w) = piece f (s.erase i) v := by
    unfold piece differences
    congr 1
    exact Finset.prod_congr rfl fun a ha =>
      congrArg delta (update_of_ne (Finset.mem_erase.mp ha).1 w v)
  rw [e]
  exact invariant_iff.mp hp

theorem Shortest.independent (h : Shortest f s v) (hb : Limited f) (hl : FLC (support f))
    (hi : i ∈ s) (hj : j ∈ s) (hne : j ≠ i) : det (v i) (v j) ≠ 0 := by
  intro hd
  obtain ⟨x,hx⟩ := h.full_line hi
  obtain ⟨y,hy⟩ := h.full_line hj
  obtain ⟨w,a,b,hw,ha,hb'⟩ :=
    common_multiple (pool_finite hl s v) hx hy (h.nz _ hi) (h.nz _ hj) hd
  have hm := Finset.mem_erase.mpr ⟨hne,hj⟩
  have hp := h.invariant hi
  rw [← piece_erase f v hm] at hp
  have hq := common_collapse (hb.act _) hp a b ha hb'
  refine (Finset.card_erase_lt_of_mem hi).not_ge
    (h.minimal _ _ ?_ (replace_factor hm hq))
  intro k hk
  by_cases he : k = j
  · rwa [he,update_self]
  · rw [update_of_ne he]
    exact h.nz k (Finset.mem_of_mem_erase hk)

def Wide (S : Region) : Prop := ∀ u : Plane, u ≠ 0 → (det u '' S).Infinite

theorem Shortest.cover (h : Shortest f s v) (hb : Limited f) (hl : FLC (support f))
    (hi : i ∈ s) (hj : j ∈ s) (hne : j ≠ i) :
    CosetCover (linesAt (pool f s v) (v i)) (v i) (v j) := by
  obtain ⟨_,hy⟩ := h.full_line hj
  exact line_cover (pool_finite hl s v) hy (h.independent hb hl hi hj hne)

theorem Shortest.on_lines (h : Shortest f s v) (hi : i ∈ s) :
    support (piece f (s.erase i) v) ⊆ linesAt (pool f s v) (v i) :=
  fun _ hx _ hy => ⟨_,Finset.erase_subset i s,(h.invariant hi).progression hx hy⟩

end PlanarTiling.Shift
