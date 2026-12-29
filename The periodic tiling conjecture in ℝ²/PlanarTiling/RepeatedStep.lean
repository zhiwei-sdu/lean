import PlanarTiling.NullCosets
import PlanarTiling.SparseOrbit

/-! The manuscript uses Δ_b = I - τ_b with τ_b u(x) = u(x-b).
A bounded solution of a repeated difference equation is periodic. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory LineMass Average Metric
open scoped Pointwise
variable {a b h x : ℝ} {P D : Set ℝ} {u v : ℝ → ℝ} {n : ℕ}

def diff (b : ℝ) (n : ℕ) (u : ℝ → ℝ) : ℝ → ℝ := (LineMass.jump (-b))^[n] u

theorem diff_zero (b : ℝ) (u : ℝ → ℝ) : diff b 0 u = u := rfl

theorem diff_next (b : ℝ) (n : ℕ) (u : ℝ → ℝ) :
    diff b (n+1) u = LineMass.jump (-b) (diff b n u) := Function.iterate_succ_apply' _ _ _

theorem diff_tame (hu : Tame u) (b : ℝ) (n : ℕ) : Tame (diff b n u) := by
  induction n with
  | zero => exact hu
  | succ n ih => rw [diff_next]; exact ih.jump _

theorem diff_bdd (hu : Bdd u) (b : ℝ) (n : ℕ) : Bdd (diff b n u) := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [diff_next]
    exact ih.sub (ih.comp (fun x => x + -b))

theorem diff_period (hu : Bdd u) (hn : 0 < n) (he : diff b n u = 0) :
    Periodic u b := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    suffices LineMass.jump (-b) u = 0 by simpa only [neg_neg] using (jump_period.mp this).neg
    clear hn
    induction n with
    | zero => exact he
    | succ n ih =>
      rw [diff_next,diff_next] at he
      exact ih (by rw [diff_next]; exact square_jump (diff_bdd hu b n) he)

theorem diff_solution (hu : Tame u) (hb : Bornology.IsBounded P)
    (he : LinearWindow.Constant (Project.light P) u 1) (b : ℝ) (n : ℕ) :
    ∃ d, Constant (lit P) (lift (diff b n u)) d := by
  have ht (k : ℕ) : ∃ d, LinearWindow.Constant (Project.light P) (diff b k u) d := by
    induction k with
    | zero => exact ⟨1,he⟩
    | succ k ih =>
      obtain ⟨d,hd⟩ := ih
      have hw := diff_tame hu b k
      rw [diff_next]
      exact ⟨_,hd.sub (hd.shift (-b)) (by rwa [Project.light_support]) hw.1 (hw.shift _).1⟩
  obtain ⟨d,hd⟩ := ht n
  exact ⟨_,lift_constant hd⟩

theorem lift_control (hu : Bdd u) : Controlled (lift u) := by
  obtain ⟨C,hC⟩ := hu
  refine ⟨C,fun x => ?_⟩
  simpa only [lift,Complex.norm_real,Real.norm_eq_abs] using hC x

theorem lift_support (u : ℝ → ℝ) : support (lift u) = support u := by
  ext x
  simp [lift,mem_support]

end PlanarTiling.Frequency
