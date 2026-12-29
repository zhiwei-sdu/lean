import PlanarTiling.MeanShift
import PlanarTiling.PhaseSplit

/-! Higher differences of bounded real sequences. The sign convention
matches the integer translation operators. -/
noncomputable section
namespace PlanarTiling.Average
open Function Set Filter Topology
abbrev Series := ℤ → ℝ
def drop1 (f : Series) : Series := fun n => f n - f (n+1)
def phase (f : Series) : Phase.Seq := fun n => Phase.frac (f n)
variable {f g : Series} {k : ℕ} {p : ℤ}

theorem Bdd.drop (hf : Bdd f) : Bdd (drop1 f) := hf.sub (hf.comp (fun n => n+1))

theorem Bdd.drop_iter (hf : Bdd f) (k : ℕ) : Bdd (drop1^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [iterate_succ_apply']; exact ih.drop

theorem drop_mean (hf : Bdd f) : mean (drop1 f) = 0 := by
  unfold drop1
  rw [mean_sub hf (hf.comp (fun i => i+1)),mean_step hf,sub_self]

theorem drop_const (he : drop1 f = 0) : f = fun _ => f 0 := by
  have hp : Periodic f 1 := fun n => (sub_eq_zero.mp (congrFun he n)).symm
  funext n
  simpa only [zsmul_eq_mul,Int.cast_id,mul_one] using hp.zsmul_eq n

theorem drop_collapse (hf : Bdd f) (he : drop1^[k] f = 0) : f = fun _ => f 0 := by
  induction k generalizing f with
  | zero =>
    change f = 0 at he
    rw [he]
    rfl
  | succ k ih =>
    have h := ih hf.drop he
    have ht := drop_mean hf
    rw [h,mean_const] at ht
    apply drop_const
    exact h.trans (funext fun _ => ht)

theorem drop_periodic (hf : Bdd f) (he : Periodic (drop1^[k] f) p) : Periodic f p := by
  let T := fun g : Series => fun n => g (n+p) - g n
  have h : Semiconj T drop1 drop1 := by
    intro g
    funext n
    simp only [T,drop1,add_right_comm n p]
    abel
  have hb : Bdd (T f) := (hf.comp (fun n => n+p)).sub hf
  have hz : drop1^[k] (T f) = 0 := by
    rw [← h.iterate_right k f]
    exact funext fun n => sub_eq_zero.mpr (he n)
  have hc := drop_collapse hb hz
  have hm : mean (T f) = 0 := by
    unfold T
    rw [mean_sub (hf.comp (fun n => n+p)) hf,mean_shift hf,sub_self]
  rw [hc,mean_const] at hm
  exact fun n => sub_eq_zero.mp ((congrFun hc n).trans hm)

theorem phase_drop (hf : phase (drop1^[k] f) = 0) : Phase.deriv^[k] (phase f) = 0 := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih =>
    have hk := ih (f := drop1 f) hf
    have hs : Semiconj (fun x : Phase.Seq => -x) Phase.deriv Phase.deriv := by
      intro g
      funext n
      simp only [Phase.deriv,Pi.neg_apply,neg_sub_neg,neg_sub]
    have he : Phase.deriv (phase f) = -(phase (drop1 f)) := by
      funext n
      simp only [Phase.deriv,phase,drop1,map_sub,Pi.neg_apply,neg_sub]
    rw [iterate_succ_apply,he,← hs.iterate_right k _,hk]
    exact neg_zero

theorem drop_cont : Continuous drop1 :=
  continuous_pi fun n => (continuous_apply n).sub (continuous_apply (n+1))

theorem drop_shift (m : ℤ) : Semiconj (fun f : Series => fun n => f (n+m)) drop1 drop1 := by
  intro g
  funext n
  simp only [drop1,add_right_comm n m]

end PlanarTiling.Average
