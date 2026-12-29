import PlanarTiling.Assembly

/-! Section 12. At a joint full-measure point one positive term forces the
two orders of a finite sum to give a positive common lattice value. -/
namespace PlanarTiling
open MeasureTheory Filter Set
noncomputable section
variable {n : ℕ}

theorem cross_at_good_point (t : Fin n → ℝ) (ht : ∀ i, 0 < t i)
    (S : Fin n → Finset (Fin n)) (hS : ∀ i, i ∈ S i)
    (b : Fin n → ℝ) (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (i j : Fin n) (x : ℝ) (hp : 0 < f (x - b j - b i))
    (hw : ∀ l k, ∃ m : ℕ, (∑ a ∈ S l, f (x - b k - b a)) = t l * m) :
    ∃ a b : ℕ, 0 < (a:ℝ) / t j ∧ (a:ℝ) / t j = (b:ℝ) / t i := by
  choose m hm using hw
  have hs (l k : Fin n) :
      (∑ r ∈ S k, ∑ s ∈ S l, f (x-b r-b s)) = t l * (↑(∑ r ∈ S k, m l r) : ℝ) := by
    rw [Nat.cast_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun r _ => hm l r)
  have h :
      (∑ r ∈ S j, ∑ s ∈ S i, f (x-b r-b s)) = ∑ s ∈ S i, ∑ r ∈ S j, f (x-b s-b r) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by rw [sub_right_comm]
  have hp' : 0 < ∑ r ∈ S j, ∑ s ∈ S i, f (x-b r-b s) :=
    Finset.sum_pos' (fun _ _ => Finset.sum_nonneg (fun _ _ => hf _))
      ⟨j,hS j,Finset.sum_pos' (fun _ _ => hf _) ⟨i,hS i,hp⟩⟩
  rw [hs] at hp'
  rw [hs,hs] at h
  refine ⟨∑ r ∈ S j, m i r,∑ s ∈ S i, m j s,div_pos ?_ (ht j),?_⟩
  · exact pos_of_mul_pos_right hp' (ht i).le
  · rw [div_eq_div_iff (ht j).ne' (ht i).ne']
    simpa only [mul_comm] using h

theorem cross_of_averages (t : Fin n → ℝ) (ht : ∀ i, 0 < t i)
    (S : Fin n → Finset (Fin n)) (hS : ∀ i, i ∈ S i)
    (b : Fin n → ℝ) (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hp : 0 < volume {x | 0 < f x})
    (hw : ∀ l, ∀ᵐ y : ℝ, ∃ m : ℕ, (∑ a ∈ S l, f (y - b a)) = t l * m) :
    CrossValues t := by
  intro i j
  have h : ∀ᵐ z : ℝ, ∀ l k, ∃ m : ℕ,
      (∑ a ∈ S l, f (z+b i+b j-b k-b a)) = t l * m := by
    rw [ae_all_iff]
    intro l
    rw [ae_all_iff]
    intro k
    exact (measurePreserving_add_right volume (b i)).quasiMeasurePreserving.ae
      ((measurePreserving_add_right volume (b j)).quasiMeasurePreserving.ae
      ((measurePreserving_sub_right volume (b k)).quasiMeasurePreserving.ae (hw l)))
  by_contra hn
  apply hp.ne'
  apply measure_mono_null _ (ae_iff.mp h)
  intro z hz he
  exact hn (cross_at_good_point t ht S hS b f hf i j (z+b i+b j)
    (by rw [add_sub_cancel_right,add_sub_cancel_right]; exact hz) he)
end
end PlanarTiling
