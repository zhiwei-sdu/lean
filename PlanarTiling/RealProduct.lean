import PlanarTiling.DirectionMean

/-! The real-valued product equation and its compatibility with
integer arrays, subtraction, and directional averaging. -/
noncomputable section
namespace PlanarTiling.Average
open Function Set Shift AddMonoidAlgebra
def product (s : Finset Plane) (v : Plane → Plane) (f : Weight) : Weight :=
  act (∏ i ∈ s, (1 - single (v i) 1 : RingOf ℝ Plane)) f

variable {s : Finset Plane} {v : Plane → Plane} {i : Plane} {f g : Weight}

theorem product_empty (v : Plane → Plane) (f : Weight) : product ∅ v f = f := by
  funext x
  simp only [product,Finset.prod_empty,act_one]

theorem product_insert (hi : i ∉ s) (v : Plane → Plane) (f : Weight) :
    product (insert i s) v f = fall (v i) (product s v f) := by
  funext x
  rw [product,Finset.prod_insert hi,act_mul,act_sub,act_one,act_single,one_mul]
  rfl

theorem product_integer (s : Finset Plane) (v : Plane → Plane) (B : Config) :
    product s v (realOf B) = realOf (Shift.piece B s v) := by
  induction s using Finset.induction_on with
  | empty => rw [product_empty,piece_empty]
  | @insert i s hi ih =>
    rw [product_insert hi,ih,piece_insert B v hi]
    funext x
    simp only [realOf,fall,delta_apply,Int.cast_sub]

theorem product_sub (s : Finset Plane) (v : Plane → Plane) (f g : Weight) :
    product s v (f-g) = product s v f - product s v g := by
  induction s using Finset.induction_on with
  | empty => simp only [product_empty]
  | @insert i s hi ih =>
    simp only [product_insert hi,ih]
    funext x
    simp only [fall,Pi.sub_apply]
    abel

theorem Bdd.product (hf : Bdd f) (s : Finset Plane) (v : Plane → Plane) :
    Bdd (Average.product s v f) := by
  induction s using Finset.induction_on with
  | empty => rwa [product_empty]
  | @insert i s hi ih => rw [product_insert hi]; exact ih.fall _

theorem project_product (hf : Bdd f) (s : Finset Plane) (v : Plane → Plane) (u : Plane) :
    project u (product s v f) = product s v (project u f) := by
  induction s using Finset.induction_on with
  | empty => simp only [product_empty]
  | @insert i s hi ih =>
    rw [product_insert hi,project_fall (hf.product _ _),ih,product_insert hi]

theorem product_remainder (hf : Bdd f) (hi : i ∉ s) (hz : product (insert i s) v f = 0) :
    product s v (f-project (v i) f) = 0 := by
  have hp : Periodic (product s v f) (v i) := by
    rw [product_insert hi] at hz
    exact fun x => (sub_eq_zero.mp (congrFun hz x)).symm
  rw [product_sub,← project_product hf,project_fixed hp,sub_self]

theorem product_integer_zero {B : Config} (h : Shift.piece B s v = 0) :
    product s v (realOf B) = 0 := by
  rw [product_integer,h]
  funext x
  simp only [realOf,Pi.zero_apply,Int.cast_zero]

end PlanarTiling.Average
