import PlanarTiling.Progressions

/-! Minimal products of translations. The labels are independent of
the steps, so a competing product can have repeated factors. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function
open scoped Pointwise

def piece (f : Config) (s : Finset Plane) (v : Plane → Plane) : Config :=
  act (differences s v) f

def pool (f : Config) (s : Finset Plane) (v : Plane → Plane) : Region :=
  {x | ∃ t ⊆ s, piece f t v x ≠ 0}

structure Shortest (f : Config) (s : Finset Plane) (v : Plane → Plane) : Prop where
  nz : ∀ i ∈ s, v i ≠ 0
  kill : piece f s v = 0
  minimal : ∀ (t : Finset Plane) (w : Plane → Plane), (∀ i ∈ t, w i ≠ 0) →
    piece f t w = 0 → s.card ≤ t.card

variable {f : Config} {s : Finset Plane} {v : Plane → Plane} {i j : Plane}

theorem minimize {C : Set Config} (h : ∃ f ∈ C, ProductZero f) :
    ∃ f ∈ C, ∃ s v, Shortest f s v ∧
      ∀ g ∈ C, ∀ (t : Finset Plane) (w : Plane → Plane), (∀ i ∈ t, w i ≠ 0) →
        piece g t w = 0 → s.card ≤ t.card := by
  classical
  let p (n : ℕ) := ∃ g ∈ C, ∃ (t : Finset Plane) (w : Plane → Plane),
    t.card = n ∧ (∀ i ∈ t, w i ≠ 0) ∧ piece g t w = 0
  have he : ∃ n, p n := by
    obtain ⟨g,hg,t,w,hn,hz⟩ := h
    exact ⟨_,g,hg,t,w,rfl,hn,hz⟩
  obtain ⟨g,hg,t,w,eq,hn,hz⟩ := Nat.find_spec he
  have hl : ∀ f ∈ C, ∀ (s : Finset Plane) (v : Plane → Plane), (∀ i ∈ s, v i ≠ 0) →
      piece f s v = 0 → t.card ≤ s.card := by
    intro f hf s v hv hk
    rw [eq]
    exact Nat.find_min' he ⟨f,hf,s,v,rfl,hv,hk⟩
  exact ⟨g,hg,t,w,⟨hn,hz,hl g hg⟩,hl⟩

theorem piece_empty (f : Config) (v : Plane → Plane) : piece f ∅ v = f := by
  funext x
  simp only [piece,differences,Finset.prod_empty,act_one]

theorem piece_erase (f : Config) (v : Plane → Plane) (hi : i ∈ s) :
    act (delta (v i)) (piece f (s.erase i) v) = piece f s v := by
  unfold piece differences
  rw [act_product,Finset.mul_prod_erase s (fun a => delta (v a)) hi]

theorem piece_insert (f : Config) (v : Plane → Plane) (hi : i ∉ s) :
    piece f (insert i s) v = act (delta (v i)) (piece f s v) := by
  unfold piece differences
  rw [act_product,Finset.prod_insert hi]

theorem pool_finite (h : FLC (support f)) (s : Finset Plane) (v : Plane → Plane) :
    FLC (pool f s v) := by
  let E := fun t => (fun g => -g) '' (↑(differences t v).support : Region)
  have he : (⋃ t ∈ (↑s.powerset : Set (Finset Plane)), E t).Finite :=
    s.powerset.finite_toSet.biUnion fun t _ => (differences t v).support.finite_toSet.image _
  apply (h.add_finite he).mono
  rintro x ⟨t,ht,hx⟩
  rw [piece,as_sum] at hx
  obtain ⟨g,hg,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact ⟨x+g,right_ne_zero_of_mul hp,-g,
    mem_biUnion (show t ∈ (↑s.powerset : Set (Finset Plane)) from Finset.mem_powerset.mpr ht)
      (show -g ∈ E t from ⟨g,hg,rfl⟩),add_neg_cancel_right x g⟩

theorem Shortest.nonempty (h : Shortest f s v) (hf : f ≠ 0) : s.Nonempty := by
  by_contra hn
  have hz := h.kill
  rw [Finset.not_nonempty_iff_eq_empty.mp hn,piece_empty] at hz
  exact hf hz

theorem Shortest.erase_ne (h : Shortest f s v) (hi : i ∈ s) : piece f (s.erase i) v ≠ 0 :=
  fun he => (Finset.card_erase_lt_of_mem hi).not_ge
    (h.minimal _ _ (fun a ha => h.nz a (Finset.mem_of_mem_erase ha)) he)

theorem Shortest.invariant (h : Shortest f s v) (hi : i ∈ s) :
    Invariant (piece f (s.erase i) v) (v i) :=
  invariant_iff.mpr ((piece_erase f v hi).trans h.kill)

theorem Shortest.full_line (h : Shortest f s v) (hi : i ∈ s) :
    ∃ x, line x (v i) ⊆ pool f s v := by
  obtain ⟨x,hx⟩ := support_nonempty_iff.mpr (h.erase_ne hi)
  exact ⟨x,fun _ hy => ⟨_,Finset.erase_subset i s,(h.invariant hi).progression hx hy⟩⟩

end PlanarTiling.Shift
