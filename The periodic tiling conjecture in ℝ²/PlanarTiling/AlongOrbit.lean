import PlanarTiling.RepeatedStep

/-! One common averaging functional for all orbits. It commutes
with differences and agrees with ordinary Cesàro limits. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory LineMass Average Metric
open scoped Pointwise
variable {a b h x : ℝ} {P D : Set ℝ} {u v : ℝ → ℝ} {n : ℕ}

def traceAt (u : ℝ → ℝ) (h x : ℝ) (k : ℤ) : ℝ := u (x+k*h)
def along (h : ℝ) (u : ℝ → ℝ) (x : ℝ) := mean (traceAt u h x)

theorem trace_bdd (hu : Bdd u) (h x : ℝ) : Bdd (traceAt u h x) := hu.comp _

theorem along_bdd (hu : Bdd u) (h : ℝ) : Bdd (along h u) := by
  obtain ⟨C,hC⟩ := hu
  exact ⟨C,fun x => abs_le.mpr (mean_bound (f := traceAt u h x)
    (a := -C) (b := C) (fun k => abs_le.mp (hC _))).1⟩

theorem along_periodic (hu : Bdd u) (h : ℝ) : Periodic (along h u) h := by
  intro x
  have he : traceAt u h (x+h) = fun k => traceAt u h x (k+1) := by
    funext k
    simp only [traceAt,Int.cast_add,Int.cast_one]
    congr 1
    ring
  rw [along,along,he,mean_step (trace_bdd hu h x)]

theorem along_diff (hu : Bdd u) (h b : ℝ) (n : ℕ) :
    along h (diff b n u) = diff b n (along h u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [diff_next,diff_next,← ih]
    funext x
    have hv := diff_bdd hu b n
    have he : traceAt (LineMass.jump (-b) (diff b n u)) h x =
        fun k => traceAt (diff b n u) h x k - traceAt (diff b n u) h (x + -b) k := by
      funext k
      simp only [traceAt,LineMass.jump,add_right_comm x (-b)]
    rw [along,he,mean_sub (trace_bdd hv _ _) (trace_bdd hv _ _)]
    rfl

theorem along_zero (hu : Bdd u) (ht : Tendsto (cesaro (lift u) h x) atTop (𝓝 0)) :
    along h u x = 0 := by
  have he (k : ℕ) : cesaro (lift u) h x k = (avg (traceAt u h x) k : ℂ) := by
    simp only [cesaro,avg,traceAt,lift,Complex.ofReal_div,Complex.ofReal_sum,
      Complex.ofReal_natCast,Int.cast_natCast]
  have hl := Complex.continuous_ofReal.continuousAt.tendsto.comp (trace_bdd hu h x).limit
  have hh : Tendsto (cesaro (lift u) h x) (tailU : Filter ℕ) (𝓝 (along h u x : ℂ)) :=
    hl.congr fun n => (he n).symm
  exact Complex.ofReal_injective ((tendsto_nhds_unique hh (ht.mono_left tailU_le)).trans
    Complex.ofReal_zero.symm)

theorem along_nonneg (hu : Bdd u) (hn : ∀ x, 0 ≤ u x) (h x : ℝ) : 0 ≤ along h u x := by
  have ht := mean_mono (Bdd.const 0) (trace_bdd hu h x) (fun _ => hn _)
  rwa [mean_const] at ht

end PlanarTiling.Frequency
