import PlanarTiling.Products
import PlanarTiling.RowOperator
import PlanarTiling.Shortest

/-! Closure of the bounded-order difference condition under finite
sums. No assumption on common factors of the summands is required. -/
noncomputable section
namespace PlanarTiling.Shift
open Function Set

variable {f g : Config} {s : Finset Plane} {v : Plane → Plane}

theorem product_zero_config : ProductZero 0 :=
  ⟨∅,id,by simp,act_vanish _⟩

theorem ProductZero.operator (h : ProductZero f) (P : Pol) : ProductZero (act P f) := by
  obtain ⟨s,v,hv,he⟩ := h
  exact ⟨s,v,hv,by rw [act_swap,he,act_vanish]⟩

theorem product_of_piece (hv : ∀ i ∈ s, v i ≠ 0)
    (h : ProductZero (piece f s v)) : ProductZero f := by
  induction s using Finset.induction_on with
  | empty => rwa [piece_empty] at h
  | @insert i s hi ih =>
    rw [piece_insert f v hi] at h
    exact ih (fun j hj => hv j (Finset.mem_insert_of_mem hj))
      (push_delta (hv i (Finset.mem_insert_self _ _)) h)

theorem ProductZero.add (hf : ProductZero f) (hg : ProductZero g) : ProductZero (f+g) := by
  obtain ⟨s,v,hv,he⟩ := hf
  apply product_of_piece hv
  rw [piece,distribute,he,zero_add]
  exact hg.operator _

theorem product_sum {I : Type*} (t : Finset I) (u : I → Config)
    (h : ∀ i ∈ t, ProductZero (u i)) : ProductZero (∑ i ∈ t, u i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact product_zero_config
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end PlanarTiling.Shift
