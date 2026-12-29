import PlanarTiling.OrbitMass

/-! Bounded signals of zero mean norm on every h-orbit form a class
stable under translation, subtraction and unit scalar multiplication. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory LineMass Average Metric
open scoped Pointwise
variable {a b h x : ℝ} {P D : Set ℝ} {u v : ℝ → ℝ} {n : ℕ}
variable {z : ℂ} {w g : Signal}

def normRow (w : Signal) (x : ℝ) := ‖w x‖

def Negligible (h : ℝ) (w : Signal) := Controlled w ∧ along h (normRow w) = 0

theorem normRow_bdd (hw : Controlled w) : Bdd (normRow w) := by
  obtain ⟨C,hC⟩ := hw
  exact ⟨C,fun x => by simpa only [normRow,abs_of_nonneg (norm_nonneg _)] using hC x⟩

theorem Negligible.shift (hw : Negligible h w) (t : ℝ) :
    Negligible h (fun y => w (y+t)) := by
  obtain ⟨⟨C,hC⟩,hm⟩ := hw
  refine ⟨⟨C,fun _ => hC _⟩,?_⟩
  funext x
  change mean _ = 0
  have e : traceAt (normRow (fun y => w (y+t))) h x = traceAt (normRow w) h (x+t) := by
    funext k
    simp only [traceAt,normRow,add_right_comm x t]
  rw [e]
  exact congrFun hm _

theorem Negligible.scale (hw : Negligible h w) (hz : ‖z‖ = 1) :
    Negligible h (fun y => z * w y) := by
  obtain ⟨⟨C,hC⟩,hm⟩ := hw
  have e : normRow (fun y => z * w y) = normRow w := by
    funext y
    rw [normRow,norm_mul,hz,one_mul]
    rfl
  exact ⟨⟨C,fun y => by rw [norm_mul,hz,one_mul]; exact hC y⟩,by rwa [e]⟩

theorem Negligible.sub (hw : Negligible h w) (hg : Negligible h g) :
    Negligible h (w-g) := by
  have hc : Controlled (w-g) := by
    obtain ⟨C,hC⟩ := hw.1
    obtain ⟨D,hD⟩ := hg.1
    exact ⟨C+D,fun y => (norm_sub_le _ _).trans (add_le_add (hC y) (hD y))⟩
  refine ⟨hc,?_⟩
  funext x
  have h₁ := trace_bdd (normRow_bdd hw.1) h x
  have h₂ := trace_bdd (normRow_bdd hg.1) h x
  have ht := mean_mono (trace_bdd (normRow_bdd hc) h x) (h₁.add h₂)
    (fun _ => norm_sub_le _ _)
  rw [mean_add h₁ h₂] at ht
  change along h (normRow (w-g)) x ≤ along h (normRow w) x + along h (normRow g) x at ht
  rw [hw.2,hg.2,Pi.zero_apply,add_zero] at ht
  exact le_antisymm ht (along_nonneg (normRow_bdd hc) (fun _ => norm_nonneg _) _ _)

theorem negligible_diff (hu : Bdd u) (hn : ∀ x, 0 ≤ u x) (he : along h u = 0)
    (b : ℝ) (n : ℕ) : Negligible h (lift (diff b n u)) := by
  induction n with
  | zero =>
    have hw : normRow (lift u) = u := by
      funext x
      rw [normRow,lift,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn x)]
    rw [diff_zero]
    exact ⟨lift_control hu,by rwa [hw]⟩
  | succ n ih =>
    rw [diff_next]
    have e : lift (LineMass.jump (-b) (diff b n u)) =
        lift (diff b n u) - (fun x => lift (diff b n u) (x + -b)) := by
      funext x
      simp only [lift,LineMass.jump,Pi.sub_apply,Complex.ofReal_sub]
    rw [e]
    exact ih.sub (ih.shift _)

theorem Negligible.mode_zero (hw : Negligible h w) (hf : Mode w h z) (hz : ‖z‖ = 1) :
    w = 0 := by
  have hn := norm_pos_iff.mp (by rw [hz]; norm_num : 0 < ‖z‖)
  funext x
  have e : traceAt (normRow w) h x = fun _ => ‖w x‖ := by
    funext k
    simp only [traceAt,normRow,hf.orbit hn,norm_mul,norm_zpow,hz,one_zpow,one_mul]
  have ht : mean (traceAt (normRow w) h x) = 0 := congrFun hw.2 _
  rw [e,mean_const] at ht
  exact norm_eq_zero.mp ht

end PlanarTiling.Frequency
