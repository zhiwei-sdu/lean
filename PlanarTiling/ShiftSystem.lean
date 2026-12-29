import PlanarTiling.ShiftDeterminant
import PlanarTiling.Differences

/-! Local displacement systems have a distinguished constant on each
row. One preliminary difference removes all these constants, including
when there is only one colour. -/
noncomputable section
namespace PlanarTiling.Shift
open Equiv Finset Function
variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G]

def permFactor (I : Type*) [Fintype I] [DecidableEq I] (B : ℕ) : ℕ :=
  (mass (univ : Finset (Perm I)) signedPerm * (B+B)).factorial

def permStep (B : ℕ) (v : I → I → G) (u : G) (σ : Perm I) : G :=
  if σ = 1 then u else permFactor I B • (permSum v σ - permSum v 1)

theorem all_differences {B : ℕ} (v : I → I → G) (F : I → G → ℤ)
    (hb : ∀ i x, (F i x).natAbs ≤ B)
    (c : I → ℤ) (h : ∀ i x, ∑ j, F j (x+v i j) = c i)
    (k : I) (u : G) : act (differences univ (permStep B v u)) (F k) = 0 := by
  let H := fun i => act (delta u) (F i)
  have hz : ∀ i x, ∑ j, H j (x+v i j) = 0 := by
    intro i x
    simp only [H,delta_apply,add_right_comm x _ u,sum_sub_distrib,h,sub_self]
  have hB (x) : (H k x).natAbs ≤ B+B := by
    unfold H
    rw [delta_apply]
    have := hb k x
    have := hb k (x+u)
    omega
  have hn : signedPerm (1 : Perm I) ≠ 0 := by simp [signedPerm]
  have he := product_of_mask hB (shift_system v H hz k) 1 (mem_univ _) hn
  have eq : differences univ (permStep B v u) =
      differences (univ.erase 1) (fun σ => permFactor I B • (permSum v σ - permSum v 1)) *
        delta u := by
    rw [differences,← prod_erase_mul _ _ (mem_univ (1 : Perm I))]
    have hu : permStep B v u 1 = u := if_pos rfl
    rw [hu]
    exact congrArg (· * delta u) (prod_congr rfl fun σ hσ =>
      congrArg delta (if_neg (ne_of_mem_erase hσ)))
  rw [eq,← act_product]
  exact he

theorem permStep_ne {B : ℕ} {v : I → I → G} {u : G}
    [IsAddTorsionFree G] (hu : u ≠ 0) (hv : Injective (permSum v)) (σ : Perm I) :
    permStep B v u σ ≠ 0 := by
  unfold permStep
  split
  · exact hu
  · rename_i hn
    have hm : permFactor I B ≠ 0 := Nat.factorial_ne_zero _
    exact smul_ne_zero hm (sub_ne_zero.mpr (fun h => hn (hv h)))

end PlanarTiling.Shift
