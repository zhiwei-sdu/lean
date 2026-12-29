import PlanarTiling.DirectionalProduct

/-! Arbitrarily many distributions and distinct fixed velocities.
A common translation may be superimposed on every displacement. -/
noncomputable section
namespace PlanarTiling.Distribution
open Set Function Metric Filter Topology
open scoped ContDiff Pointwise
variable {U K H : Region} {v w : Plane} {f g : Plane → ℂ}
variable {T : Dual U} {m : ℕ} {B C : ℝ}
variable {I : Type} [Fintype I] {F : I → Dual U} {h : ℕ → I → Plane}
variable {d : ℕ → ℝ} {a : I → Plane}

theorem moments_separate (ha : Injective a) (hm : ∀ n, moment F a n = 0)
    (s : Finset I) (hs : ∀ i ∉ s, F i = 0) : Separated F := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty =>
    exact ⟨[],by simp [AdmissibleList],fun i => hs i (by simp)⟩
  | @insert i s hi ih =>
    let G := fun j => gen U (a j-a i) (F j)
    have hm' (n : ℕ) : moment G a n = 0 := by
      unfold G
      rw [moment_step,hm,hm,map_zero,sub_zero]
    have hg (j : I) (hj : j ∉ s) : G j = 0 := by
      by_cases hji : j = i
      · subst j
        unfold G
        rw [gen_sub,sub_self]
      exact (congrArg (gen U (a j-a i)) (hs j (by simp [hji,hj]))).trans (map_zero _)
    obtain ⟨l,hl,hkill⟩ := ih hm' hg
    let k := s.toList.map fun j => (a j - a i,(0:ℂ))
    have hvalid : AdmissibleList (k ++ l) := by
      intro q hq
      rcases List.mem_append.mp hq with h|h
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
        exact sub_ne_zero.mpr (ha.ne (fun e => hi (e ▸ Finset.mem_toList.mp hj)))
      exact hl q h
    let L := productD U (k ++ l)
    have ht (j : I) (hj : j ≠ i) : L (F j) = 0 := by
      by_cases h : j ∈ s
      · have hc : (a j - a i,(0:ℂ)) ∈ k := List.mem_map.mpr ⟨j,Finset.mem_toList.mpr h,rfl⟩
        unfold L
        rw [productD_append,Module.End.mul_apply]
        apply killed_factor hc
        rw [← Module.End.mul_apply,(productD_comm _ _ _).eq,Module.End.mul_apply,
          gen_factor,LinearMap.neg_apply,map_neg]
        exact neg_eq_zero.mpr (hkill j)
      rw [hs j (by simp [hj,h]),map_zero]
    refine ⟨k++l,hvalid,fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      have hz : ∑ j, F j = 0 := by simpa only [moment,pow_zero,Module.End.one_apply] using hm 0
      have hh := congrArg L hz
      rw [map_sum,map_zero,Finset.sum_eq_single i (fun j _ h => ht j h) (by simp)] at hh
      exact hh
    exact ht j hj

theorem lemmaA1_homothetic (ho : IsOpen U) (hr : ∀ i, Regular (F i)) (ha : Injective a)
    (hd : Tendsto d atTop (𝓝 0)) (hn : ∀ n, d n ≠ 0)
    {y : ℕ → Plane} (hy : Tendsto y atTop (𝓝 0))
    (he : LocalZero F (fun n i => y n + d n • a i)) : Separated F := by
  have ht := he.subtract ho hy
  simp only [add_sub_cancel_left] at ht
  exact moments_separate ha (LocalZero.moments ho hr hd hn ht) Finset.univ (by simp)

end PlanarTiling.Distribution
