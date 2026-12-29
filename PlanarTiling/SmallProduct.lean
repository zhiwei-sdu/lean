import PlanarTiling.DistinctRows

/-! Integer-valued functions satisfying a family of local translation
identities have nonzero small steps annihilating every function by
the same product of differences. The constant may vary by identity. -/
noncomputable section
namespace PlanarTiling.Shift
open Filter Function Topology Equiv Metric MeasureTheory
variable {X I G : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup G]
    {l : Filter X} {h : X → I → G}

omit [DecidableEq I] in
theorem permSum_limit {v : X → I → I → G}
    (hv : ∀ i j, Tendsto (fun n => v n i j) l (𝓝 0)) (σ : Perm I) :
    Tendsto (fun n => permSum (v n) σ) l (𝓝 0) := by
  simpa only [permSum,Finset.sum_const_zero] using
    (tendsto_finset_sum (a := fun _ => (0 : G)) (f := fun i n => v n (σ i) i)
      Finset.univ fun i _ => hv (σ i) i)

theorem permStep_limit {v : X → I → I → G} {u : X → G}
    (hv : ∀ i j, Tendsto (fun n => v n i j) l (𝓝 0)) (hu : Tendsto u l (𝓝 0))
    (B : ℕ) (σ : Perm I) : Tendsto (fun n => permStep B (v n) (u n) σ) l (𝓝 0) := by
  by_cases hs : σ = 1
  · simpa only [permStep,if_pos hs] using hu
  · simpa only [permStep,if_neg hs,sub_zero,smul_zero] using
      ((permSum_limit hv σ).sub (permSum_limit hv 1)).nsmul (permFactor I B)

variable [l.NeBot] [IsAddTorsionFree G] [MeasurableSpace G] [NormedSpace ℝ G] [Nontrivial G]
    {μ : Measure G} {p : G} {r R : ℝ} {F : I → G → ℤ} {B : ℕ}

theorem small_product (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ)
    (hr : r < R) (hb : ∀ i x, (F i x).natAbs ≤ B)
    (hlim : ∀ i, Tendsto (fun n => h n i) l (𝓝 0))
    (hi : ∀ᶠ n in l, Injective (h n)) (c : X → ℤ)
    (hs : ∀ᶠ n in l, ∀ᵐ x ∂μ, x ∈ ball p R → ∑ i, F i (x+h n i) = c n) :
    ∃ d : ℕ → Perm I → G, (∀ n σ, d n σ ≠ 0) ∧
      (∀ σ, Tendsto (fun n => d n σ) atTop (𝓝 0)) ∧
      ∀ i, ∀ᶠ n in atTop, ∀ᵐ x ∂μ, x ∈ ball p r →
        act (differences Finset.univ (d n)) (F i) x = 0 := by
  let E := fun n : ℕ => 1/((n:ℝ)+1)
  have hE (n) : 0 < E n := by unfold E; positivity
  have hm (n) : ∀ᶠ q in l, (∀ j, ‖h q j‖ < E n) ∧
      (∀ᵐ x ∂μ, x ∈ ball p R → ∑ i, F i (x+h q i) = c q) :=
    (eventually_all.mpr fun j => (tendsto_zero_iff_norm_tendsto_zero.mp (hlim j)).eventually
      (gt_mem_nhds (hE n))).and hs
  choose a ha he using fun n => late_matrix hlim hi (hm n)
  let v := fun n i => h (a n i)
  have hv (i j) : Tendsto (fun n => v n i j) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => ((ha n i).1 j).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨w,hw⟩ := exists_ne (0 : G)
  let u := fun n => E n • w
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa only [zero_smul] using tendsto_one_div_add_atTop_nhds_zero_nat.smul
      (tendsto_const_nhds (x := w))
  refine ⟨fun n => permStep B (v n) (u n),?_,permStep_limit hv hu B,?_⟩
  · intro n σ
    exact permStep_ne (smul_ne_zero (hE n).ne' hw) (he n) σ
  · intro k
    apply small_system tr hr hb hv hu (fun n i => c (a n i)) _ k
    apply Eventually.of_forall
    intro n
    filter_upwards [ae_all_iff.mpr (fun i => (ha n i).2)] with x hx hxr i
    exact hx i hxr

end PlanarTiling.Shift
