import PlanarTiling.PairEstimate

/-! The threshold for a local identity may depend on the compact window
but is uniform over the tests supported in that window. -/
noncomputable section
namespace PlanarTiling.Distribution
open Set Function Metric Filter Topology
open scoped ContDiff Pointwise
variable {U K H : Region} {v w : Plane} {f g : Plane → ℂ}
variable {T : Dual U} {m : ℕ} {B C : ℝ}
variable {I : Type} [Fintype I] {F : I → Dual U} {h : ℕ → I → Plane}

def LocalZero (F : I → Dual U) (h : ℕ → I → Plane) : Prop :=
  ∀ K, IsCompact K → K ⊆ U → ∀ᶠ n in atTop, ∀ f : Scalar, On K f →
    ∑ i, pair (F i) (trans (h n i) f) = 0

def Shrink (h : ℕ → I → Plane) := ∀ i, Tendsto (fun n => h n i) atTop (𝓝 0)

theorem LocalZero.subtract (he : LocalZero F h) (ho : IsOpen U)
    {d : ℕ → Plane} (hd : Tendsto d atTop (𝓝 0)) :
    LocalZero F (fun n i => h n i - d n) := by
  intro K hk hu
  obtain ⟨δ,hδ,hs⟩ := hk.exists_cthickening_subset_open ho hu
  filter_upwards [he _ hk.cthickening hs,hd.eventually (ball_mem_nhds _ hδ)] with n hn hm
  intro φ hφ
  rw [dist_zero_right] at hm
  have eq := hn _ (hφ.translated (show ‖-d n‖ ≤ δ by rw [norm_neg]; exact hm.le))
  simpa only [trans_add,sub_eq_add_neg] using eq

theorem LocalZero.test (he : LocalZero F h) (hf : f ∈ tests U) :
    ∀ᶠ n in atTop, ∑ i, pair (F i) (trans (h n i) f) = 0 := by
  obtain ⟨K,hk,hu,hf⟩ := hf
  exact (he K hk hu).mono fun _ hn => hn _ hf

theorem LocalZero.balance (he : LocalZero F h) (ho : IsOpen U) (hs : Shrink h)
    (hr : ∀ i, Regular (F i)) : ∑ i, F i = 0 := by
  apply LinearMap.ext
  intro φ
  have ht (i : I) : Tendsto (fun n => pair (F i) (trans (h n i) φ.val)) atTop
      (𝓝 (F i φ)) := by
    have ha := (pair_continuous ho (hr i) φ.property).tendsto.comp (hs i)
    simpa only [trans_zero,pair_eq _ φ.property] using ha
  have hh := tendsto_finset_sum (f := fun i n => pair (F i) (trans (h n i) φ.val))
    (a := fun i => F i φ) Finset.univ fun i _ => ht i
  rw [LinearMap.sum_apply,LinearMap.zero_apply]
  exact tendsto_nhds_unique (hh.congr' (he.test φ.property))
    (tendsto_const_nhds (x := 0))

theorem LocalZero.deriv (he : LocalZero F h) (ho : IsOpen U) (hs : Shrink h) (v : Plane) :
    LocalZero (fun i => derivative U v (F i)) h := by
  intro K hk hu
  obtain ⟨δ,hδ,ht⟩ := hk.exists_cthickening_subset_open ho hu
  have hm (i : I) : ∀ᶠ n in atTop, ‖h n i‖ ≤ δ :=
    ((hs i).eventually (ball_mem_nhds _ hδ)).mono fun _ hx =>
      (show ‖_‖ < δ by simpa only [mem_ball,dist_zero_right] using hx).le
  filter_upwards [he K hk hu,eventually_all.mpr hm] with n hn ha
  intro φ hφ
  have hz := hn _ (hφ.deriv hk v)
  calc
    _ = ∑ i, -pair (F i) (trans (h n i) (partialD v φ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmem : trans (h n i) φ ∈ tests U := ⟨_,hk.cthickening,ht,hφ.translated (ha i)⟩
      rw [pair_deriv _ hmem,partial_trans]
    _ = 0 := by rw [Finset.sum_neg_distrib,hz,neg_zero]

end PlanarTiling.Distribution
