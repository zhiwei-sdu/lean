import PlanarTiling.PeriodicDecomposition

/-! For a family of integral rows the finite-step equation and the
mass bound alone determine a finite set of possible densities. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
variable {J L : Finset ℝ} {Y : Type*} {g : Y → ℝ → ℝ}

theorem density_list (ha : 0 < a) (C : ℝ) :
    ∃ D : Set ℝ, D.Finite ∧ ∀ w v, Bound w a C → IntegralWeights w →
      FinalValues w a v → Tame v → density v ∈ D := by
  obtain ⟨N,hN⟩ := exists_nat_gt C
  refine ⟨_,(finite_Icc (-(N:ℤ)) N).image (fun n : ℤ => (n:ℝ)/a),?_⟩
  intro w v hC hi h hv
  obtain ⟨m,hm⟩ := integral_charge hv (h.integral hi) ha
  rw [density_periodic hv ha h.period,hm]
  refine ⟨m,?_,rfl⟩
  have he := charge_le (h.bound hC) hv.1 (a := 0) (b := a)
    (by rw [sub_zero,abs_of_pos ha])
  rw [hm] at he
  have h₁ := abs_le.mp (he.trans hN.le)
  rw [mem_Icc]
  exact_mod_cast h₁

theorem finite_choices (D : ℝ → Set ℝ) (hD : ∀ a ∈ J, (D a).Finite) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ u : ℝ → ℝ, (∀ a ∈ J, u a ∈ D a) → ∑ a ∈ J, u a ∈ E := by
  induction J using Finset.induction_on with
  | empty => exact ⟨{0},finite_singleton _,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨E,hE,h⟩ := ih fun a ha => hD a (Finset.mem_insert_of_mem ha)
    refine ⟨_,(hD i (Finset.mem_insert_self _ _)).add hE,fun u hu => ?_⟩
    rw [Finset.sum_insert hi]
    exact add_mem_add (hu i (Finset.mem_insert_self _ _))
      (h u (fun a ha => hu _ (Finset.mem_insert_of_mem ha)))

theorem finite_densities (hg : ∀ y, Tame (g y)) (hi : ∀ y, IntegralWeights (g y))
    (hb : ∀ R, ∃ C, ∀ y, Bound (g y) R C) (h : Soluble g) :
    (range fun y => density (g y)).Finite := by
  classical
  obtain ⟨J,hJ,hk⟩ := h
  choose C hC using hb
  choose! D hD he using fun a ha => density_list (hJ.1 a ha) (C a)
  obtain ⟨E,hE,hu⟩ := finite_choices D hD
  apply hE.subset
  rintro _ ⟨y,rfl⟩
  obtain ⟨u,h⟩ := decomposition hJ (hg y) (hk y)
  change density (g y) ∈ E
  rw [h.2,density_sum J u (fun i hi => (h.1 i hi).2)]
  exact hu (fun a => density (u a)) (fun i hi' =>
    he i hi' _ _ (hC i y) (hi y) (h.1 i hi').1 (h.1 i hi').2)

end PlanarTiling.LineMass
