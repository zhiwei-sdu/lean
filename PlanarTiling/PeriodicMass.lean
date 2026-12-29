import PlanarTiling.LineDensity

/-! A periodic row has density equal to its signed mass per period.
The error in replacing its primitive by this linear function is a
bounded periodic function. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}

def residue (w : ℝ → ℝ) (t x : ℝ) := charge w 0 x - x * (charge w 0 t / t)

theorem residue_period (h : Tame w) (ht : 0 < t) (hp : Periodic w t) :
    Periodic (residue w t) t := by
  intro x
  have he := charge_shift w t 0 x
  rw [show (fun z => w (z+t)) = w from funext hp,zero_add] at he
  have hu : t * (charge w 0 t / t) = charge w 0 t := mul_div_cancel₀ _ ht.ne'
  unfold residue
  rw [add_mul,hu]
  linarith [charge_add h.1 0 t (x+t)]

theorem residue_bdd (h : Tame w) (ht : 0 < t) (hp : Periodic w t) :
    Bdd (residue w t) := by
  obtain ⟨C,hC⟩ := h.2 t
  refine ⟨C + t * |charge w 0 t / t|,?_⟩
  intro x
  obtain ⟨n,hn,_⟩ := Strip.offset_unique ht x
  rw [← (residue_period h ht hp).int_mul n x]
  have hx : |x+n*t| ≤ t := by rw [abs_of_nonneg hn.1]; exact hn.2.le
  apply (abs_sub _ _).trans
  refine add_le_add (charge_le hC h.1 (by rwa [sub_zero])) ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

theorem density_periodic (h : Tame w) (ht : 0 < t) (hp : Periodic w t) :
    density w = charge w 0 t / t := by
  let c := charge w 0 t / t
  have hb : Bdd (fun n : ℤ => residue w t n) := (residue_bdd h ht hp).comp _
  have he (n : ℤ) : units w n = c + (residue w t ((n+1:ℤ) : ℝ) - residue w t n) := by
    rw [Int.cast_add,Int.cast_one]
    simp only [units,residue,c,add_mul,one_mul]
    linarith [charge_add h.1 0 (n:ℝ) (n+1)]
  exact (mean_boundary (Bdd.const c) hb he).trans (mean_const c)

end PlanarTiling.LineMass
