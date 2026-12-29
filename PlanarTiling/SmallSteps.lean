import PlanarTiling.FiniteTests

/-! Sequences of arbitrarily small group elements form an additive
subgroup. Evaluation transports every finite difference identity. -/
noncomputable section
namespace PlanarTiling.Shift
open Filter Function Topology Equiv

section
variable {G H I : Type*} [AddCommGroup G] [AddCommGroup H]

theorem pull_differences (e : G →+ H) (s : Finset I) (v : I → G)
    (f : H → ℤ) (x : H) (y : G) :
    act (differences s v) (fun z => f (x+e z)) y =
      act (differences s (fun i => e (v i))) f (x+e y) := by
  classical
  induction s using Finset.induction_on generalizing y with
  | empty => simp [differences]
  | insert i s hi ih =>
    simp only [differences,Finset.prod_insert hi,act_mul,delta_apply]
    unfold differences at ih
    rw [ih,ih,map_add,add_assoc]

variable [Fintype I] [DecidableEq I]

theorem map_permStep (e : G →+ H) (B : ℕ) (v : I → I → G) (u : G)
    (σ : Perm I) : e (permStep B v u σ) =
      permStep B (fun i j => e (v i j)) (e u) σ := by
  unfold permStep
  split
  · rfl
  · simp only [map_nsmul,map_sub,permSum,map_sum]

end

variable {X : Type*} (l : Filter X) (G : Type*) [NormedAddCommGroup G]

def smallGroup : AddSubgroup (X → G) where
  carrier := {v | Tendsto v l (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' := by
    intro u v hu hv
    change Tendsto u l (𝓝 0) at hu
    change Tendsto v l (𝓝 0) at hv
    simpa only [zero_add] using hu.add hv
  neg_mem' := by
    intro u hu
    change Tendsto u l (𝓝 0) at hu
    simpa only [neg_zero] using hu.neg

def evalSmall (n : X) : ↥(smallGroup l G) →+ G where
  toFun u := u.val n
  map_zero' := rfl
  map_add' _ _ := rfl

theorem evalSmall_limit (u : ↥(smallGroup l G)) :
    Tendsto (fun n => evalSmall l G n u) l (𝓝 0) := u.property

end PlanarTiling.Shift
