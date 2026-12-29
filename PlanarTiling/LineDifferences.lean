import PlanarTiling.RateEquation

/-! Real one-dimensional translation operators, independent of
the planar integer operators. Products have an unordered index set. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
variable {J L : Finset ℝ} {Y : Type*} {g : Y → ℝ → ℝ}
open Shift AddMonoidAlgebra

def jump (a : ℝ) (w : ℝ → ℝ) : ℝ → ℝ := fun x => w x - w (x+a)

def steps (J : Finset ℝ) (w : ℝ → ℝ) : ℝ → ℝ :=
  act (∏ a ∈ J, (1 - single a 1 : RingOf ℝ ℝ)) w

theorem jump_zero (a : ℝ) : jump a 0 = 0 := funext fun _ => sub_self _

theorem jump_period : jump a w = 0 ↔ Periodic w a :=
  ⟨fun h x => (sub_eq_zero.mp (congrFun h x)).symm,
    fun h => funext fun x => sub_eq_zero.mpr (h x).symm⟩

theorem jump_sub (a : ℝ) (w v : ℝ → ℝ) : jump a (w-v) = jump a w - jump a v := by
  funext x
  simp only [jump,Pi.sub_apply]
  abel

theorem jump_comm (a b : ℝ) (w : ℝ → ℝ) : jump a (jump b w) = jump b (jump a w) := by
  funext x
  simp only [jump,add_right_comm x a b]
  abel

theorem steps_empty (w : ℝ → ℝ) : steps ∅ w = w := by
  funext x
  rw [steps,Finset.prod_empty,act_one]

theorem steps_insert (h : a ∉ J) (w : ℝ → ℝ) :
    steps (insert a J) w = jump a (steps J w) := by
  funext x
  rw [steps,Finset.prod_insert h,act_mul,act_sub,act_one,act_single,one_mul]
  rfl

theorem steps_comm (J : Finset ℝ) (a : ℝ) (w : ℝ → ℝ) :
    steps J (jump a w) = jump a (steps J w) := by
  induction J using Finset.induction_on with
  | empty => rw [steps_empty,steps_empty]
  | @insert i s hi ih => rw [steps_insert hi,ih,steps_insert hi,jump_comm i a]

theorem split_steps (ha : a ∈ J) (w : ℝ → ℝ) :
    steps J w = jump a (steps (J.erase a) w) := by
  simpa only [Finset.insert_erase ha] using steps_insert (Finset.notMem_erase a J) w

theorem steps_sub (J : Finset ℝ) (w v : ℝ → ℝ) :
    steps J (w-v) = steps J w - steps J v := by
  induction J using Finset.induction_on with
  | empty => simp only [steps_empty]
  | @insert i s hi ih => simp only [steps_insert hi,ih,jump_sub]

theorem steps_zero (J : Finset ℝ) : steps J 0 = 0 := by
  induction J using Finset.induction_on with
  | empty => rw [steps_empty]
  | @insert i s hi ih => rw [steps_insert hi,ih,jump_zero]

theorem steps_period (ha : a ∈ J) (h : Periodic w a) : steps J w = 0 := by
  rw [split_steps ha,← steps_comm,jump_period.mpr h,steps_zero]

theorem Tame.jump (h : Tame w) (a : ℝ) : Tame (LineMass.jump a w) := h.sub (h.shift a)

theorem tame_steps (h : Tame w) (J : Finset ℝ) : Tame (steps J w) := by
  induction J using Finset.induction_on with
  | empty => rwa [steps_empty]
  | @insert i s hi ih => rw [steps_insert hi]; exact ih.jump _

end PlanarTiling.LineMass
