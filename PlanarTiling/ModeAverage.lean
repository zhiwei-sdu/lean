import PlanarTiling.CountComb

/-! The Cesàro mean of a bounded nonconstant mode vanishes by a
telescoping identity. Only frequency one can carry nonzero mean. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory
open scoped Pointwise
variable {I : Type} [Fintype I] {K : Type} [Field K]
open Metric
variable {t h R : ℝ} {P D : Set ℝ} {z c : ℂ} {w : Signal} {b : I → ℝ}

def cesaro (w : Signal) (h x : ℝ) (N : ℕ) :=
  (∑ n ∈ Finset.range N, w (x+(n:ℝ)*h)) / (N:ℂ)

theorem avg_mode_zero (hf : Mode w h z) (hb : Controlled w) (hz : z ≠ 1) (x : ℝ) :
    Tendsto (cesaro w h x) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hb
  let f := fun n : ℕ => w (x+(n:ℝ)*h)
  have he (n : ℕ) : f (n+1) - f n = (z-1) * f n := by
    simp only [f,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc,sub_mul]
    rw [hf]
  have ht (N : ℕ) : (z-1) * (∑ n ∈ Finset.range N, f n) = f N - f 0 := by
    rw [Finset.mul_sum]
    simp_rw [← he,Finset.sum_range_sub]
  have hh : Tendsto (fun N : ℕ => (f N - f 0) / (N:ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat (C+C))
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
      (add_le_add (hC _) (hC _))) (by positivity)
  have he' := hh.div_const (z-1)
  rw [zero_div] at he'
  refine he'.congr fun n => ?_
  rw [← ht,div_right_comm,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz)]
  rfl

theorem avg_sum_zero {E : Finset ℂ} {v : ℂ → Signal} (x : ℝ)
    (he : ∀ z ∈ E, Tendsto (cesaro (v z) h x) atTop (𝓝 0)) :
    Tendsto (cesaro (∑ z ∈ E, v z) h x) atTop (𝓝 0) := by
  have hs := tendsto_finset_sum (f := fun z => cesaro (v z) h x)
    (a := fun _ => (0:ℂ)) E he
  rw [Finset.sum_const_zero] at hs
  refine hs.congr fun n => ?_
  simp only [cesaro,Finset.sum_apply,← Finset.sum_div]
  rw [Finset.sum_comm]

omit [Fintype I] in
theorem coefficient_active (hf : Mode w h z) (hz : z ≠ 0)
    (hw : OnGrid (support w) (range b) h) (hn : w ≠ 0) :
    ∃ i, w (b i) ≠ 0 := by
  obtain ⟨x,hx⟩ : ∃ x, w x ≠ 0 := not_forall.mp (fun h => hn (funext h))
  obtain ⟨y,⟨i,rfl⟩,n,rfl⟩ := hw x hx
  rw [hf.orbit hz] at hx
  exact ⟨i,right_ne_zero_of_mul hx⟩

theorem average_or_integer (hh : 0 < h) (hm : MeasurableSet P) (hb : Bornology.IsBounded P)
    (ha : Apart b h) (hw : OnGrid (support w) (range b) h) (hf : Mode w h z)
    (hu : Controlled w) (hz : z ≠ 0) (he : Constant (lit P) w c)
    (hn : ¬ ∃ n : ℕ, volume.real P / h = (n:ℝ)) (x : ℝ) :
    Tendsto (cesaro w h x) atTop (𝓝 0) := by
  by_cases ht : z = 1
  · subst z
    by_cases hw' : w = 0
    · unfold cesaro
      simpa only [hw',Pi.zero_apply,Finset.sum_const_zero,zero_div]
        using (tendsto_const_nhds (x := (0:ℂ)) (f := (atTop : Filter ℕ)))
    obtain ⟨i,hi⟩ := coefficient_active hf hz hw hw'
    obtain ⟨d,hd⟩ := active_comb hh hm hb ha hw hf hz he hi
    exact (hn (integer_ratio hm hb hh hd)).elim
  exact avg_mode_zero hf hu ht x

end PlanarTiling.Frequency
