import PlanarTiling.MeanShift

/-! Simultaneously realize zero-mean constraints on a prescribed
progression. The filter is proper because a finite sum of such tests
again has zero mean and is either zero or at least one. -/
noncomputable section
namespace PlanarTiling.Average
open Filter Function Set
variable {f g : ℤ → ℝ} {a : ℤ}

structure Sparse (f : ℤ → ℝ) : Prop where
  bound : Bdd f
  avg_zero : mean f = 0
  gap : ∀ n, f n = 0 ∨ 1 ≤ f n

theorem Sparse.nonneg (hf : Sparse f) (n : ℤ) : 0 ≤ f n :=
  (hf.gap n).elim (fun h => h.ge) (fun h => zero_le_one.trans h)

theorem Sparse.add (hf : Sparse f) (hg : Sparse g) : Sparse (fun n => f n + g n) := by
  refine ⟨hf.bound.add hg.bound,?_,?_⟩
  · rw [mean_add hf.bound hg.bound,hf.avg_zero,hg.avg_zero,add_zero]
  intro n
  rcases hf.gap n with h|h
  · simp only [h,zero_add]
    exact hg.gap n
  · exact Or.inr (h.trans (le_add_of_nonneg_right (hg.nonneg n)))

theorem sparse_zero : Sparse (fun _ => 0) :=
  ⟨Bdd.const _,mean_const _,fun _ => Or.inl rfl⟩

def zeros (a : ℤ) : Filter ℤ where
  sets := {s | ∃ f, Sparse f ∧ ∀ k, f (a*k) = 0 → k ∈ s}
  univ_sets := ⟨_,sparse_zero,fun _ _ => mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨f,hf,he⟩ h
    exact ⟨_,hf,fun n hn => h (he n hn)⟩
  inter_sets := by
    rintro _ _ ⟨f,hf,he⟩ ⟨g,hg,hh⟩
    refine ⟨_,hf.add hg,fun n hn => ?_⟩
    have h := hf.nonneg (a*n)
    have h' := hg.nonneg (a*n)
    exact ⟨he n (by linarith),hh n (by linarith)⟩

theorem zeros_ne (ha : a ≠ 0) : (zeros a).NeBot := by
  constructor
  intro h
  have he : (∅ : Set ℤ) ∈ zeros a := h.symm ▸ (show (∅ : Set ℤ) ∈ (⊥ : Filter ℤ) by simp)
  obtain ⟨f,hf,ht⟩ := he
  obtain ⟨k,hk⟩ := zero_multiple hf.bound hf.avg_zero hf.gap ha
  exact ht k hk

theorem zeros_realize (ha : a ≠ 0) :
    ∃ u : Ultrafilter ℤ, ∀ f, Sparse f → ∀ᶠ n in (u : Filter ℤ), f (a*n) = 0 := by
  haveI := zeros_ne ha
  refine ⟨Ultrafilter.of (zeros a),fun f hf => ?_⟩
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  exact ⟨_,hf,fun _ h => h⟩

end PlanarTiling.Average
