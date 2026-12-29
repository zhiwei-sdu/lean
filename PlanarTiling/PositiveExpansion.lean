import PlanarTiling.RateProduct

/-! The summands of a nonnegative row are nonnegative, since each
is obtained as an exact eventual value. Their entire supports
therefore lie in the original support. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
open Project Shift
variable {A Ω : Region} {F H : Weight} {M : Config} {p : Plane} {S : Set ℝ}
variable {s : Finset Plane} {d : Plane → Plane} {g : ℝ → ℝ} {J : Finset ℝ}
variable {u : ℝ → ℝ → ℝ} {U : Set ℝ}

theorem FinalValues.nonneg (h : FinalValues w a v) (hn : ∀ z, 0 ≤ w z) (z : ℝ) :
    0 ≤ v z := by
  obtain ⟨n,he⟩ := (h z).exists
  rw [← he]
  exact hn _

theorem Expansion.support_subset (h : Expansion J w u) (hn : ∀ z, 0 ≤ w z)
    (ha : a ∈ J) : support (u a) ⊆ support w := by
  intro z hz
  have h' (t) (ht : t ∈ J) : 0 ≤ u t z := (h.1 t ht).1.nonneg hn _
  have hu : 0 < u a z := lt_of_le_of_ne (h' a ha) (Ne.symm hz)
  have hw : u a z ≤ w z := by
    rw [h.2,Finset.sum_apply]
    exact Finset.single_le_sum h' ha
  exact (hu.trans_le hw).ne'

theorem Expansion.one_period (h : Expansion J w u) (hJ : Reduced J)
    (he : ∀ a ∈ J, ∀ b ∈ J, u a ≠ 0 → u b ≠ 0 → Related a b) :
    ∃ t : ℝ, 0 < t ∧ Periodic w t := by
  classical
  by_cases hn : ∃ a ∈ J, u a ≠ 0
  · obtain ⟨a,ha,hne⟩ := hn
    have he' : w = u a := by
      rw [h.2,Finset.sum_eq_single_of_mem a ha]
      exact fun b hb hba => by_contra fun h' => hba (hJ.2 _ hb _ ha (he _ hb _ ha h' hne))
    exact ⟨a,hJ.1 a ha,he' ▸ (h.1 _ ha).1.period⟩
  push Not at hn
  exact ⟨1,one_pos,by rw [h.2,Finset.sum_eq_zero hn]; exact fun _ => rfl⟩

theorem flc_forces_ratio (hl : FLC S) (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ n : ℕ, ray x a n ∈ S) (hy : ∀ m : ℤ, y+m*b ∈ S) : Related a b := by
  classical
  by_contra hn
  choose m hm _ using fun n => Strip.offset_unique hb (ray (x-y) a n)
  let f := fun n => ray (x-y) a n + m n*b
  have hi : Injective f := orbit_injective ha.ne' hn _ m
  have hf := hl (Icc 0 b) isCompact_Icc.isBounded
  apply (infinite_range_of_injective hi)
  apply hf.subset
  rintro _ ⟨n,rfl⟩
  exact ⟨⟨_,hx n,_,hy (-m n),by simp only [Int.cast_neg,neg_mul,f,ray]; ring⟩,
    Ico_subset_Icc_self (hm n)⟩

theorem Expansion.period_of_flc (h : Expansion J w u) (hJ : Reduced J)
    (hn : ∀ z, 0 ≤ w z) (hl : FLC (support w)) : ∃ t : ℝ, 0 < t ∧ Periodic w t := by
  apply h.one_period hJ
  intro a ha b hb hua hub
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hua
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hub
  apply flc_forces_ratio (x := x) (y := y) hl (hJ.1 _ ha) (hJ.1 _ hb)
  · intro n
    apply h.support_subset hn ha
    exact ((h.1 _ ha).1.period.nat_mul n x).trans_ne hx
  intro n
  apply h.support_subset hn hb
  exact ((h.1 _ hb).1.period.int_mul n y).trans_ne hy

end PlanarTiling.LineMass
