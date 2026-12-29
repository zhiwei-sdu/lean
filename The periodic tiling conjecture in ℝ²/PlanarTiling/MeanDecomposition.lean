import PlanarTiling.RealProduct

/-! Products of differences give a sum of nonnegative directional
means and a common periodic remainder. The projections need not
commute with one another. -/
noncomputable section
namespace PlanarTiling.Average
open Set Function Shift

def Shared (s : Finset Plane) (v : Plane → Plane) (d : Plane) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, j ≠ i → d ∈ lattice (v i) (v j)

def residual (s : Finset Plane) (v : Plane → Plane) (f : Weight) : Weight :=
  fun x => f x - ∑ i ∈ s, project (v i) f x

variable {s : Finset Plane} {v : Plane → Plane} {f : Weight} {d : Plane}

theorem Shared.mono (h : Shared s v d) {t : Finset Plane} (ht : t ⊆ s) :
    Shared t v d := fun i hi j hj => h i (ht hi) j (ht hj)

theorem project_variation (hf : Bdd f) (hz : product s v f = 0) (hd : Shared s v d)
    (x : Plane) :
    f (x+d) - f x = ∑ i ∈ s, (project (v i) f (x+d) - project (v i) f x) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [product_empty] at hz
    simp only [hz,Pi.zero_apply,sub_self,Finset.sum_empty]
  | @insert i s hi ih =>
    have hh := ih (f := f-project (v i) f) (hf.sub (hf.project (v i))) (product_remainder hf hi hz)
      (hd.mono (Finset.subset_insert _ _))
    have he (j : Plane) (hj : j ∈ s) :
        project (v j) (f-project (v i) f) (x+d) - project (v j) (f-project (v i) f) x =
          project (v j) f (x+d) - project (v j) f x := by
      have h1 := project_keep (project_period hf (v i)) (v j)
      have h2 := project_period (hf.project (v i)) (v j)
      have hx := period_span h1 h2 (hd i (Finset.mem_insert_self _ _) j
        (Finset.mem_insert_of_mem hj) (fun he => hi (he ▸ hj))) x
      rw [project_sub hf (hf.project _),Pi.sub_apply,Pi.sub_apply,hx,sub_sub_sub_cancel_right]
    rw [Finset.sum_insert hi,← Finset.sum_congr (s₁ := s) rfl he,← hh]
    simp only [Pi.sub_apply]
    abel

theorem residual_period (hf : Bdd f) (hz : product s v f = 0) (hd : Shared s v d) :
    Periodic (residual s v f) d := by
  intro x
  have he := project_variation hf hz hd x
  rw [Finset.sum_sub_distrib] at he
  unfold residual
  linarith

theorem decomposition (s : Finset Plane) (v : Plane → Plane) (f : Weight) (x : Plane) :
    f x = residual s v f x + ∑ i ∈ s, project (v i) f x :=
  (sub_add_cancel _ _).symm

end PlanarTiling.Average
