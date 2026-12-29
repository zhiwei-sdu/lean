import PlanarTiling.HorizontalImages

/-! Separation of vertical factors from all other factors. On
a true vertical factor the row equation is one-dimensional. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
open Project Shift
variable {A Ω : Region} {F H : Weight} {M : Config} {p : Plane} {S : Set ℝ}
variable {s : Finset Plane} {d : Plane → Plane} {g : ℝ → ℝ} {J : Finset ℝ}

theorem real_delta (M : Config) (p : Plane) :
    realOf (act (delta p) M) = realOf M - (fun z => realOf M (z+p)) := by
  funext z
  simp only [realOf,delta_apply,Int.cast_sub,Pi.sub_apply]

theorem tame_delta (h : Tame (realOf M)) (p : Plane) :
    Tame (realOf (act (delta p) M)) := by
  rw [real_delta]
  exact h.sub (h.shift _)

theorem row_vertical (M : Config) (hp : p.1 = 0) :
    row (realOf (act (delta p) M)) = fun x => jump p.2 (row (realOf M) x) := by
  funext x y
  rw [real_delta]
  simp only [row,Pi.sub_apply,jump]
  rw [show ((x,y) : Plane)+p = (x,y+p.2) by ext <;> simp [hp]]

theorem row_solvable (ht : Tame (realOf M)) (hs : ∀ i ∈ s, (d i).1 = 0)
    (hd : ∀ i ∈ s, d i ≠ 0) (hk : Shift.piece M s d = 0) :
    Soluble (row (realOf M)) := by
  induction s using Finset.induction_on generalizing M with
  | empty =>
    rw [piece_empty] at hk
    exact soluble_zero fun x => by funext y; simp [row,realOf,hk]
  | @insert i s hi ih =>
    have hx := hs i (Finset.mem_insert_self _ _)
    have hn : (d i).2 ≠ 0 := fun hz => hd i (Finset.mem_insert_self _ _) (Prod.ext hx hz)
    have he : Shift.piece (act (delta (d i)) M) s d = 0 := by
      rw [piece_insert M d hi,Shift.piece,act_swap] at hk
      exact hk
    apply soluble_step (fun x => ht.row x) hn
    rw [← row_vertical M hx]
    exact ih (tame_delta ht _) (fun j hj => hs j (Finset.mem_insert_of_mem hj))
      (fun j hj => hd j (Finset.mem_insert_of_mem hj)) he

theorem split_product (ht : Tame (realOf M)) (hp : ProductZero M) :
    ∃ (s : Finset Plane) (d : Plane → Plane), (∀ i ∈ s, (d i).1 ≠ 0) ∧
      Soluble (row (realOf (Shift.piece M s d))) := by
  classical
  obtain ⟨s,d,hd,he⟩ := hp
  let V := fun i => (d i).1 = 0
  let T := s.filter V
  let U := s.filter fun i => ¬ V i
  refine ⟨U,d,fun i hi => (Finset.mem_filter.mp hi).2,?_⟩
  apply row_solvable (s := T) (d := d) (tame_piece ht _ _)
    (fun _ hi => (Finset.mem_filter.mp hi).2) (fun _ hi => hd _ (Finset.mem_filter.mp hi).1)
  rw [Shift.piece,Shift.piece,act_product,differences,differences]
  rw [Finset.prod_filter_mul_prod_filter_not s V]
  exact he

end PlanarTiling.LineMass
