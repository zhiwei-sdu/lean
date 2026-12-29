import PlanarTiling.LocalSeparation

/-! Compare two alternating sums over labelled cubes. Agreement on
all faces involving at least two steps leaves exactly the origin
and the single-step terms. -/
noncomputable section
namespace PlanarTiling.Shift
variable {I G : Type*} [NormedAddCommGroup G] {s : Finset I} {v w : I → G}
    {x y : G} {f : G → ℤ}

theorem first_vertices
    (he : ∀ t ⊆ s, 2 ≤ t.card →
      f (x+∑ i ∈ t, v i) = f (y+∑ i ∈ t, w i)) :
    act (differences s v) f x - act (differences s w) f y =
      f x - f y - ∑ i ∈ s, (f (x+v i) - f (y+w i)) := by
  classical
  induction s using Finset.induction_on generalizing x y with
  | empty => simp [differences]
  | insert i s hi ih =>
    have hu := ih (x := x) (y := y)
      (fun t ht => he t (ht.trans (Finset.subset_insert _ _)))
    have hs (t : Finset I) (ht : t ⊆ s) (hc : 1 ≤ t.card) :
        f (x+v i+∑ j ∈ t, v j) = f (y+w i+∑ j ∈ t, w j) := by
      have hne : i ∉ t := mt (@ht i) hi
      have h := he (insert i t) (Finset.insert_subset_insert i ht)
        (by rw [Finset.card_insert_of_notMem hne]; omega)
      rwa [Finset.sum_insert hne,Finset.sum_insert hne,← add_assoc,← add_assoc] at h
    have ht := ih (x := x+v i) (y := y+w i) (fun t h' h'' => hs t h' (by omega))
    have hz : ∑ j ∈ s, (f (x+v i+v j)-f (y+w i+w j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      apply sub_eq_zero.mpr
      simpa only [Finset.sum_singleton] using
        hs {j} (Finset.singleton_subset_iff.mpr hj) (by simp)
    rw [hz,sub_zero] at ht
    rw [apply_insert hi,apply_insert hi,delta_apply,delta_apply,Finset.sum_insert hi]
    omega

end PlanarTiling.Shift
