import PlanarTiling.FillingLimit

/-! One limit per direction suffices. On each arithmetic line
the resulting coefficient is either constant or the binary array
itself. Conditions obtained earlier survive later limits. -/
noncomputable section
namespace PlanarTiling.Average
open Function Set Filter Shift

def Follows (d : Plane) (b f : Weight) : Prop :=
  ∀ x (k : ℤ), f (x+k • d) ≠ f x → b x = f x

variable {l : Filter ℤ} {u d : Plane} {C : Board} {f f' : Weight}
    {s t : Finset Plane} {v : Plane → Plane} {b b' : Weight} {H H' : Plane → Weight}

theorem Follows.limit [l.NeBot] (h : Follows d b f)
    (hb : Agrees l u b b') (hf : Agrees l u f f') : Follows d b' f' := by
  intro x k hne
  obtain ⟨n,h1,h2,h3⟩ := ((hb x).and ((hf x).and (hf (x+k • d)))).exists
  rw [add_right_comm] at h3
  rw [← h1,← h2]
  exact h _ k (by rwa [h3,h2])

theorem Filling.next (F : Filling C s v d b H) {i : Plane} (hi : i ∈ s) :
    ∃ c K, Filling C s v d c K ∧ Follows d c (K i) ∧
      ∀ j ∈ s, Follows d b (H j) → Follows d c (K j) := by
  obtain ⟨l,hl⟩ := zeros_realize (a := 1) one_ne_zero
  have h0 : ∀ f, Sparse f → ∀ᶠ m in (l : Filter ℤ), f m = 0 := by
    simpa only [one_mul] using hl
  have hb : (range b).Finite := by
    apply (show ({(0:ℝ),1} : Set ℝ).Finite by simp).subset
    rintro _ ⟨x,rfl⟩
    exact F.binary x
  obtain ⟨c,hc⟩ := agree_exists hb l (v i)
  have he (j : Plane) (hj : j ∈ s) := agree_exists (F.values hj) l (v i)
  choose! K hK using he
  refine ⟨c,K,F.limit (F.step _ hi) hc hK,?_,fun j hj h => h.limit hc (hK j hj)⟩
  have hi' (x : Plane) : K i x = H i x := by
    obtain ⟨m,hm⟩ := (hK i hi x).exists
    exact hm.symm.trans ((F.along i hi).zsmul m x)
  intro x k hn
  rw [hi',hi'] at hn
  obtain ⟨m,h1,h2⟩ := ((hc x).and (F.match_limit hi hn h0)).exists
  rw [hi']
  exact h1.symm.trans h2

theorem Filling.process (F : Filling C s v d b H) (ht : t ⊆ s) :
    ∃ c K, Filling C s v d c K ∧ ∀ i ∈ t, Follows d c (K i) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨b,H,F,fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert i t hi ih =>
    have hs := Finset.insert_subset_iff.mp ht
    obtain ⟨b',K,hk,hp⟩ := ih hs.2
    obtain ⟨c,U,hc,hu,hm⟩ := hk.next hs.1
    refine ⟨c,U,hc,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|he
    · exact hu
    · exact hm _ (hs.2 he) (hp _ he)

theorem Follows.line (h : Follows d b f) {x : Plane} {n : ℤ}
    (hn : f (x+n • d) ≠ f x) (k : ℤ) : b (x+k • d) = f (x+k • d) := by
  by_cases he : f (x+k • d) = f x
  · apply h _ (n-k)
    rw [sub_zsmul,he,show x+k • d+(n • d+ -(k • d)) = x+n • d by abel]
    exact hn
  · apply h _ (-k)
    rw [neg_zsmul,add_neg_cancel_right]
    exact Ne.symm he

end PlanarTiling.Average
