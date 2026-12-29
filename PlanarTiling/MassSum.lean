import PlanarTiling.PeriodicMass

/-! Additivity and integrality of the period mass. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}

theorem tame_zero : Tame (0 : ℝ → ℝ) := by
  refine ⟨fun W _ => by simp,fun _ => ⟨0,?_⟩⟩
  intro x s _
  simp

theorem Tame.add (h : Tame w) (g : Tame v) : Tame (w+v) := by
  simpa only [sub_sub_cancel,sub_zero,sub_neg_eq_add,zero_sub] using
    h.sub (tame_zero.sub g)

theorem density_add (h : Tame w) (g : Tame v) :
    density (w+v) = density w + density v := by
  have he := density_sub (h.add g) g
  rw [add_sub_cancel_right] at he
  linarith

variable {I : Type*}

theorem tame_sum (s : Finset I) (u : I → ℝ → ℝ) (h : ∀ i ∈ s, Tame (u i)) :
    Tame (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact tame_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem density_sum (s : Finset I) (u : I → ℝ → ℝ) (h : ∀ i ∈ s, Tame (u i)) :
    density (∑ i ∈ s, u i) = ∑ i ∈ s, density (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,density_zero]
  | @insert i s hi ih =>
    have h' := fun j hj => h j (Finset.mem_insert_of_mem (s := s) hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,density_add (h i (Finset.mem_insert_self _ _))
      (tame_sum s u h'),ih h']

def IntegralWeights (w : ℝ → ℝ) : Prop := ∀ z, ∃ m : ℤ, w z = (m:ℝ)

theorem integral_charge (h : Tame w) (hw : IntegralWeights w) (ht : 0 < t) :
    ∃ n : ℤ, charge w 0 t = n := by
  classical
  let F := finite_charge h.1 0 t
  choose m hm using hw
  refine ⟨∑ z ∈ F.toFinset, m z,?_⟩
  rw [charge,finsum_eq_sum_of_support_subset _ F.coe_toFinset.ge,Int.cast_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hu : spanWeight 0 t z ≠ 0 := right_ne_zero_of_mul (F.mem_toFinset.mp hz)
  rw [span_eq ht.le] at hu ⊢
  split
  · rw [mul_one,hm]
  · rename_i hn
    exact (hu (if_neg hn)).elim

end PlanarTiling.LineMass
