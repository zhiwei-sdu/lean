import PlanarTiling.Mean

/-! Translation invariance follows from a telescoping boundary
term. A nonnegative integer function of zero mean has a zero on
every nontrivial arithmetic progression through the origin. -/
noncomputable section
namespace PlanarTiling.Average
open Filter Function Set Topology
variable {f : ℤ → ℝ}

theorem avg_step (f : ℤ → ℝ) (m : ℕ) :
    avg (fun i => f (i+1)) m - avg f m = (f m - f 0) / (m:ℝ) := by
  rw [avg,avg,← sub_div,← Finset.sum_sub_distrib]
  have h := Finset.sum_range_sub (fun i : ℕ => f i) m
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero] at h
  rw [h]

theorem mean_step (hf : Bdd f) : mean (fun i => f (i+1)) = mean f := by
  have ht := ((hf.comp (fun i => i+1)).limit.sub hf.limit)
  obtain ⟨C,hC⟩ := hf
  have hp := tendsto_natCast_atTop_atTop (R := ℝ)
  have hm (n : ℕ) : |f n - f 0| ≤ C+C := (abs_sub _ _).trans (add_le_add (hC _) (hC _))
  have h : Tendsto (fun n => avg (fun i => f (i+1)) n - avg f n)
      (tailU : Filter ℕ) (𝓝 0) := by
    apply Tendsto.mono_left _ tailU_le
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (hp.const_div_atTop (-(C+C))) (hp.const_div_atTop (C+C))
    · intro n
      simp only [avg_step]
      exact div_le_div_of_nonneg_right (abs_le.mp (hm n)).1 (by positivity)
    · intro n
      simp only [avg_step]
      exact div_le_div_of_nonneg_right (abs_le.mp (hm n)).2 (by positivity)
  exact sub_eq_zero.mp (tendsto_nhds_unique ht h)

theorem mean_shift (hf : Bdd f) (k : ℤ) : mean (fun i => f (i+k)) = mean f := by
  have hp : Periodic (fun k => mean (fun i => f (i+k))) 1 := by
    intro x
    simpa only [add_assoc,add_comm 1 x] using mean_step (hf.comp (fun i => i+x))
  simpa only [zsmul_eq_mul,Int.cast_id,mul_one,add_zero] using hp.zsmul_eq k

theorem zero_multiple (hf : Bdd f) (he : mean f = 0)
    (h0 : ∀ n, f n = 0 ∨ 1 ≤ f n) {a : ℤ} (ha : a ≠ 0) :
    ∃ k : ℤ, f (a*k) = 0 := by
  by_contra! hn
  let s := Finset.Ico (0:ℤ) |a|
  let g := fun (j i : ℤ) => f (i + -j)
  have hb (j : ℤ) (_ : j ∈ s) : Bdd (g j) := hf.comp _
  have hh (i : ℤ) : 1 ≤ ∑ j ∈ s, g j i := by
    have hl : ∀ j ∈ s, 0 ≤ g j i := by
      intro j _
      rcases h0 (i + -j) with h|h
      · exact h.ge
      · exact zero_le_one.trans h
    have hp := abs_pos.mpr ha
    have hm : i % |a| ∈ s := Finset.mem_Ico.mpr
      ⟨Int.emod_nonneg i hp.ne',Int.emod_lt_of_pos i hp⟩
    refine le_trans ?_ (Finset.single_le_sum hl hm)
    apply (h0 _).resolve_left
    have hd : a ∣ i + -(i % |a|) := by
      rw [← abs_dvd a]
      exact ⟨i / |a|,by linarith [Int.emod_add_mul_ediv i |a|]⟩
    obtain ⟨k,hk⟩ := hd
    exact fun e => hn k (hk ▸ e)
  have h := mean_mono (Bdd.const 1) (Bdd.sum s hb) hh
  rw [mean_const,mean_sum s hb] at h
  simp only [g,mean_shift hf,he,Finset.sum_const_zero] at h
  exact one_pos.not_ge h

end PlanarTiling.Average
