import PlanarTiling.AlongOrbit

/-! A nonnegative translation-bounded row has bounded total mean mass
on finitely many inequivalent h-orbits. An incommensurate second period
of the mean therefore forces that mean to vanish. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory LineMass Average Metric
open scoped Pointwise
variable {a b h x : ℝ} {P D : Set ℝ} {u v : ℝ → ℝ} {n : ℕ}

theorem orbit_sum_bound (hu : Tame u) {C : ℝ} (hc : Bound u h C)
    {y : ℕ → ℝ} (hy : ∀ i, y i ∈ Ico 0 h) (hi : Injective y) (N : ℕ) :
    ∑ i ∈ Finset.range N, along h u (y i) ≤ C := by
  classical
  let f := fun i => traceAt u h (y i)
  have hb (i) (_ : i ∈ Finset.range N) : Bdd (f i) := trace_bdd hu.bdd _ _
  have hh (k : ℤ) : ∑ i ∈ Finset.range N, f i k ≤ C := by
    let g := fun i => y i + (k:ℝ)*h
    have hg : Injective g := fun _ _ e => hi (add_right_cancel e)
    have he := hc (k*h) ((Finset.range N).image g) (by
      intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      simpa only [g,Real.dist_eq,add_sub_cancel_right,abs_of_nonneg (hy i).1]
        using (hy i).2.le)
    rw [Finset.sum_image hg.injOn] at he
    exact le_trans (Finset.sum_le_sum fun _ _ => le_abs_self _) he
  have ht := mean_mono (Bdd.sum _ hb) (Bdd.const C) hh
  rwa [mean_sum _ hb,mean_const] at ht

theorem second_period_zero (hu : Tame u) (hn : ∀ x, 0 ≤ u x) (hh : 0 < h)
    (hb : b ≠ 0) (hr : ¬ Related b h) (hp : Periodic (along h u) b) :
    along h u = 0 := by
  obtain ⟨C,hC⟩ := hu.2 h
  funext x
  apply le_antisymm _ (along_nonneg hu.bdd hn _ _)
  by_contra! hx
  change 0 < along h u x at hx
  obtain ⟨N,hN⟩ := exists_nat_gt (C/along h u x)
  choose m hm _ using fun k => Strip.offset_unique hh (ray x b k)
  have ht := orbit_sum_bound hu hC hm (orbit_injective hb hr x m) N
  have he (k : ℕ) : along h u (ray x b k + m k*h) = along h u x :=
    ((along_periodic hu.bdd h).int_mul (m k) _).trans (hp.nat_mul k _)
  simp only [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at ht
  exact ((div_lt_iff₀ hx).mp hN).not_ge ht

theorem diff_zero_mean (hu : Tame u) (hn : ∀ x, 0 ≤ u x) (hh : 0 < h)
    (hb : b ≠ 0) (hr : ¬ Related b h) (hn' : 0 < n)
    (he : ∀ x, Tendsto (cesaro (lift (diff b n u)) h x) atTop (𝓝 0)) :
    along h u = 0 := by
  apply second_period_zero hu hn hh hb hr
  apply diff_period (n := n) (along_bdd hu.bdd h) hn'
  rw [← along_diff hu.bdd]
  exact funext fun x => along_zero (diff_bdd hu.bdd b n) (he x)

end PlanarTiling.Frequency
