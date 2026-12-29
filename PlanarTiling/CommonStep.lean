import PlanarTiling.PhaseElimination

/-! Uniformize periods on a finite set of representatives, then
over the finitely many directions. No uniformity of the initial
arithmetic periods in the base point is assumed. -/
noncomputable section
namespace PlanarTiling.Average
open Function Set Shift

theorem simultaneously {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop)
    (h : ∀ i ∈ s, ∃ n, 0 < n ∧ P i n)
    (hm : ∀ i ∈ s, ∀ n k, P i n → P i (k*n)) :
    ∃ q : ℕ, 0 < q ∧ ∀ i ∈ s, P i q := by
  classical
  choose! p hp he using h
  refine ⟨∏ i ∈ s, p i,Finset.prod_pos hp,fun i hi => ?_⟩
  obtain ⟨b,hb⟩ := Finset.dvd_prod_of_mem p hi
  rw [hb,mul_comm]
  exact hm i hi _ _ (he i hi)

theorem Shared.nsmul {s : Finset Plane} {v : Plane → Plane} {d : Plane}
    (hd : Shared s v d) (m : ℕ) : Shared s v (m • d) :=
  fun i hi j hj hne => (Corner.spanL _ _).nsmul_mem (hd i hi j hj hne) m

theorem area_nsmul_ne {u d : Plane} (h : areaMap u d ≠ 0) {m : ℕ} (hm : 0 < m) :
    areaMap u (m • d) ≠ 0 := by
  rw [map_nsmul,nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') h

namespace Pattern
variable {C : Board} (P : Pattern C) {i : Plane}

theorem uniform_phase (hi : i ∈ P.s) :
    ∃ m : ℕ, 0 < m ∧ Periodic (fun x => Phase.frac (P.h i x)) (m • P.d) := by
  classical
  let S := C.sites_local _ (domain_bdd (P.v i) P.d)
  obtain ⟨m,hm,he⟩ := simultaneously S.toFinset
    (fun x q => Periodic (phase (trace (P.h i) x P.d)) (q:ℤ))
    (fun x _ => P.phase_cyclic hi x) (by
      intro x _ n k hn
      simpa only [Nat.cast_mul,nsmul_eq_mul] using hn.nsmul k)
  refine ⟨m,hm,fun x => ?_⟩
  change Phase.frac (P.h i (x+m • P.d)) = Phase.frac (P.h i x)
  by_cases hx : x ∈ C.E
  · obtain ⟨y,hy,a,b,rfl⟩ :=
      domain_rep (P.transversal i hi) (P.allowed _ hi).1 P.permitted.1 hx
    have h := he y (S.mem_toFinset.mpr hy) b
    have ha (z : Plane) : P.h i (y+a • P.v i+z) = P.h i (y+z) := by
      rw [add_right_comm,(P.h_period i).zsmul a _]
    rw [add_assoc (y+a • P.v i),ha,ha]
    simpa only [phase,trace,add_smul,natCast_zsmul] using h
  have hz (z : Plane) (hh : z ∈ C.allowed) : P.h i (x+z) = 0 :=
    notMem_support.mp fun h => hx ((hh.1 x).mpr (P.h_support hi h))
  rw [hz _ (C.allowed.nsmul_mem P.permitted m),
    show P.h i x = 0 from notMem_support.mp (fun h => hx (P.h_support hi h))]

theorem common_step : ∃ m : ℕ, 0 < m ∧ ∀ i ∈ P.s,
    Periodic (fun x => Phase.frac (P.h i x)) (m • P.d) ∧
    C.RowStable (P.v i) (m • P.d) (P.h i) := by
  apply simultaneously
  · intro i hi
    obtain ⟨a,ha,h1⟩ := P.uniform_phase hi
    obtain ⟨b,hb,h2⟩ := P.row_period hi
    refine ⟨a*b,Nat.mul_pos ha hb,?_,?_⟩
    · rw [mul_comm,mul_smul]
      exact h1.nsmul b
    · rw [mul_smul]
      exact h2.nsmul (C.allowed.nsmul_mem P.permitted _) _
  · rintro i _ n k ⟨hp,hr⟩
    rw [mul_smul]
    exact ⟨hp.nsmul k,hr.nsmul (C.allowed.nsmul_mem P.permitted _) k⟩

end Pattern
end PlanarTiling.Average
