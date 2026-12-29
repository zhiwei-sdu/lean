import PlanarTiling.IntervalMass
import PlanarTiling.MeanShift

/-! The density of a signed row is the mean of its unit interval
masses. A bounded endpoint correction has zero contribution. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}

def units (w : ℝ → ℝ) (n : ℤ) := charge w n (n+1)
def density (w : ℝ → ℝ) := mean (units w)

theorem mean_boundary {f g u : ℤ → ℝ} (hf : Bdd f) (hu : Bdd u)
    (he : ∀ n, g n = f n + (u (n+1) - u n)) : mean g = mean f := by
  have h₁ : Bdd (fun n => u (n+1)) := hu.comp _
  rw [funext he,mean_add hf (h₁.sub hu),mean_sub h₁ hu,mean_step hu,sub_self,add_zero]

theorem mean_scale {f : ℤ → ℝ} (hf : Bdd f) (a : ℝ) :
    mean (fun n => f n * a) = mean f * a := by
  apply Tendsto.limUnder_eq
  have he : avg (fun n => f n * a) = fun i => avg f i * a := by
    funext i
    rw [avg,avg,← Finset.sum_mul]
    ring
  rw [he]
  exact hf.limit.mul_const _

theorem scale_bdd {f : ℤ → ℝ} (h : Bdd f) (a : ℝ) : Bdd (fun n => f n * a) := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C * |a|,fun n => (abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_right (hC n) (abs_nonneg _))⟩

theorem Tame.short (h : Tame w) (t : ℝ) :
    Bdd (fun n : ℤ => charge w n (n+t)) := by
  obtain ⟨C,hC⟩ := h.2 |t|
  exact ⟨C,fun n => charge_le hC h.1 (by rw [add_sub_cancel_left])⟩

theorem Tame.units (h : Tame w) : Bdd (LineMass.units w) := h.short 1

theorem Tame.density_shift (h : Tame w) (t : ℝ) :
    density (fun z => w (z+t)) = density w := by
  apply mean_boundary h.units (h.short t)
  intro n
  simp only [LineMass.units,charge_shift,Int.cast_add,Int.cast_one]
  linarith [charge_add h.1 (n:ℝ) (n+t) (n+1+t),charge_add h.1 (n:ℝ) (n+1) (n+1+t)]

theorem density_sub (h : Tame w) (g : Tame v) :
    density (w-v) = density w - density v := by
  have he : units (w-v) = fun n => units w n - units v n := by
    funext n
    exact charge_sub h.1 g.1 _ _
  rw [density,he,mean_sub h.units g.units]
  rfl

theorem density_zero : density 0 = 0 := by
  have he : units 0 = fun _ => 0 := by funext n; simp [units,charge]
  rw [density,he,mean_const]

end PlanarTiling.LineMass
