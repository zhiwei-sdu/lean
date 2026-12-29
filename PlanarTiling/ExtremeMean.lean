import PlanarTiling.Filling

/-! Reapply a directional mean to the variation identity. It
recovers the increment of just one summand. This remains true after
any finite-alphabet limit and fixes the binary endpoint values. -/
noncomputable section
namespace PlanarTiling.Average
open Function Set Shift Filter

theorem Shared.zsmul {s : Finset Plane} {v : Plane → Plane} {d : Plane}
    (hd : Shared s v d) (m : ℤ) : Shared s v (m • d) :=
  fun i hi j hj hne => (Corner.spanL _ _).zsmul_mem (hd i hi j hj hne) m

theorem bdd_unit {f : Weight} (h : ∀ x, f x ∈ Icc (0:ℝ) 1) : Bdd f :=
  ⟨1,fun x => by rw [abs_of_nonneg (h x).1]; exact (h x).2⟩

namespace Filling
variable {C : Board} {s : Finset Plane} {v : Plane → Plane}
    {d x e i : Plane} {b : Weight} {H : Plane → Weight}
    (F : Filling C s v d b H)

include F

theorem project_identity (hi : i ∈ s) (he : Shared s v e) (x : Plane) :
    project (v i) b (x+e) - project (v i) b x = H i (x+e) - H i x := by
  have hb := bdd_unit (fun x => (F.binary x).unit)
  have hh (j : Plane) (hj : j ∈ s) := bdd_unit (F.band j hj)
  let U := fun j n => trace (H j) (x+e) (v i) n - trace (H j) x (v i) n
  have hdiff : (fun n => trace b (x+e) (v i) n - trace b x (v i) n) =
      fun n => ∑ j ∈ s, U j n := by
    funext n
    simp only [trace,U,add_right_comm x e]
    exact F.variation e he _
  have hd j hj : Bdd (U j) := ((hh j hj).trace _ _).sub ((hh j hj).trace _ _)
  have hmean j hj : mean (U j) = project (v i) (H j) (x+e) - project (v i) (H j) x :=
    mean_sub ((hh j hj).trace _ _) ((hh j hj).trace _ _)
  unfold project
  rw [← mean_sub (hb.trace _ _) (hb.trace _ _),hdiff,mean_sum s hd,Finset.sum_eq_single_of_mem i hi]
  · rw [hmean i hi,project_fixed (F.along i hi)]
  intro j hj hne
  have hp := period_span (project_period (hh _ hj) (v i)) (project_keep (F.along _ hj) (v i))
    (he i hi j hj hne)
  rw [hmean j hj,hp x,sub_self]

theorem projection_bound (u p : Plane) :
    project u b p ∈ Icc (0:ℝ) 1 :=
  (mean_bound (f := trace b p u) (fun _ => (F.binary _).unit)).1

theorem extreme (hi : i ∈ s) {n : ℤ} (hne : H i (x+n • d) ≠ H i x) :
    Bit (H i x) ∧ project (v i) b x = H i x := by
  have hh := frac_endpoints (F.band i hi _) (F.band i hi _)
    ((F.modulo i hi).zsmul n x) hne
  have h := F.project_identity hi (F.shared.zsmul n) x
  have h1 := F.projection_bound (v i) (x+n • d)
  have h2 := F.projection_bound (v i) x
  refine ⟨hh.2,?_⟩
  rcases hh with ⟨h3|h3,h4|h4⟩ <;> first
    | exact (hne (h3.trans h4.symm)).elim
    | linarith [h1.1,h1.2,h2.1,h2.2]

theorem match_limit (hi : i ∈ s) {n : ℤ} (hne : H i (x+n • d) ≠ H i x)
    {l : Ultrafilter ℤ} (hl : ∀ f, Sparse f → ∀ᶠ m in (l : Filter ℤ), f m = 0) :
    ∀ᶠ m in (l : Filter ℤ), b (x+m • v i) = H i x := by
  obtain ⟨hx,he⟩ := F.extreme hi hne
  have hb := (bdd_unit (fun t => (F.binary t).unit)).trace x (v i)
  rcases hx with h|h
  · rw [h] at he ⊢
    apply hl (trace b x (v i))
    refine ⟨hb,he,fun m => ?_⟩
    exact (F.binary _).imp id (fun hk => hk.ge)
  rw [h] at he ⊢
  let g : Series := fun m => 1 - trace b x (v i) m
  have hg : Sparse g := by
    refine ⟨(Bdd.const 1).sub hb,?_,fun m => ?_⟩
    · unfold g
      rw [mean_sub (Bdd.const 1) hb,mean_const,show mean _ = _ from he,sub_self]
    rcases F.binary (x+m • v i) with ht|ht <;> simp only [g,trace,ht] <;> norm_num
  exact (hl _ hg).mono fun _ hm => (sub_eq_zero.mp hm).symm

end Filling
end PlanarTiling.Average
