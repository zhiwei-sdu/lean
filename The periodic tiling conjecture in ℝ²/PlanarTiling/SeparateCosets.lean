import PlanarTiling.ModeAverage

/-! Lemma 10.2. All cosets have constant convolution separately.
Unless the length ratio is an integer, every forward orbit mean is zero. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory
open scoped Pointwise
variable {I : Type} [Fintype I] {K : Type} [Field K]
open Metric
variable {t h R : ℝ} {P D : Set ℝ} {z c : ℂ} {w : Signal} {b : I → ℝ}

def Separate (P : Set ℝ) (w : Signal) (b : I → ℝ) (h : ℝ) : Prop :=
  (∀ i, ∃ d : ℂ, Constant (lit P) ((line (b i) h).indicator w) d) ∧
  ((∃ n : ℕ, volume.real P / h = (n:ℝ)) ∨
    ∀ x, Tendsto (cesaro w h x) atTop (𝓝 0))

omit [Fintype I] in
theorem Separate.nonzero_mean (hs : Separate P w b h) {x : ℝ}
    (hc : c ≠ 0) (ht : Tendsto (cesaro w h x) atTop (𝓝 c)) :
    ∃ n : ℕ, volume.real P / h = (n:ℝ) :=
  hs.2.resolve_right fun he => hc (tendsto_nhds_unique ht (he x))

theorem mode_constant_line (hh : 0 < h) (hm : MeasurableSet P) (hb : Bornology.IsBounded P)
    (ha : Apart b h) (hw : OnGrid (support w) (range b) h) (hf : Mode w h z)
    (hz : z ≠ 0) (he : Constant (lit P) w c) (i : I) :
    ∃ d, Constant (lit P) ((line (b i) h).indicator w) d := by
  by_cases hn : w (b i) = 0
  · refine ⟨0,Eventually.of_forall fun x => ?_⟩
    rw [mode_line hh.ne' hf hz,hn,zero_mul]
  obtain ⟨d,hd⟩ := active_comb hh hm hb ha hw hf hz he hn
  refine ⟨w (b i) * d,?_⟩
  filter_upwards [(measurePreserving_sub_right volume (b i)).quasiMeasurePreserving.ae hd]
    with x hx
  rw [mode_line hh.ne' hf hz,hx]

theorem combine_lines {E : Finset ℂ} {v : ℂ → Signal} (y : ℝ) (hh : 0 < h)
    (hb : Bornology.IsBounded P)
    (he : ∀ z ∈ E, ∃ d, Constant (lit P) ((line y h).indicator (v z)) d) :
    ∃ d, Constant (lit P) ((line y h).indicator (∑ z ∈ E, v z)) d := by
  classical
  choose! d hd using he
  let u := fun z => (line y h).indicator (v z)
  have hu : (line y h).indicator (∑ z ∈ E, v z) = ∑ z ∈ E, u z := by
    funext x
    by_cases hx : x ∈ line y h <;> simp [u,hx,Finset.sum_apply]
  have hl (z : ℂ) : LocFinite (support (u z)) :=
    (line_local y hh.ne').mono support_indicator_subset
  refine ⟨∑ z ∈ E, d z,?_⟩
  have ht : ∀ᵐ x ∂volume, ∀ z ∈ E, sum (lit P) (u z) x = d z :=
    E.eventually_all.mpr hd
  filter_upwards [ht] with x hx
  rw [hu,sum_rows E u _ (by rwa [lit_support]) (fun z _ => hl z)]
  exact Finset.sum_congr rfl hx

theorem separate (hh : 0 < h) (hm : MeasurableSet P) (hb : Bornology.IsBounded P)
    (hp : 0 < volume P) (ha : Apart b h) (hw : OnGrid (support w) (range b) h)
    (hu : Controlled w) (he : Constant (lit P) w c) : Separate P w b h := by
  obtain ⟨R,hR⟩ := lit_kernel hb hp
  obtain ⟨E,hE,hd⟩ := decompose hR (finite_range b) hh.ne'
  obtain ⟨v,hv,rfl⟩ := hd w hu hw c he
  have hn (z : ℂ) (hz : z ∈ E) : z ≠ 0 := norm_pos_iff.mp (by rw [hE z hz]; norm_num)
  constructor
  · intro i
    refine combine_lines _ hh hb fun z hz => ?_
    obtain ⟨hf,hs,_,_,hc⟩ := hv z
    exact mode_constant_line hh hm hb ha hs hf (hn z hz) hc i
  by_cases ht : ∃ n : ℕ, volume.real P / h = (n:ℝ)
  · exact Or.inl ht
  right
  intro x
  refine avg_sum_zero x fun z hz => ?_
  obtain ⟨hf,hs,hb',_,hc⟩ := hv z
  exact average_or_integer hh hm hb ha hs hf hb' (hn z hz) hc ht x

theorem lemma102 (hm : MeasurableSet P) (hb : Bornology.IsBounded P)
    (hp : 0 < volume P) (ht : 0 < t) (hd : D.Finite) (hw : OnGrid (support w) D t)
    (hu : Controlled w) (he : Constant (lit P) w c) :
    ∃ (d : ℕ) (J : Type) (_ : Fintype J) (u : J → ℝ), 0 < d ∧
      Apart u (t/d) ∧ OnGrid (support w) (range u) (t/d) ∧ Separate P w u (t/d) := by
  obtain ⟨d,J,inst,u,hp',ha,hr⟩ := refine_grid ht hd
  have hs : OnGrid (support w) (range u) (t/d) := fun _ hx => hr _ (hw _ hx)
  exact ⟨d,J,inst,u,hp',ha,hs,separate (by positivity) hm hb hp ha hs hu he⟩

end PlanarTiling.Frequency
