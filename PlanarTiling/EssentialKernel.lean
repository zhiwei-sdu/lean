import PlanarTiling.GridSpectrum

/-! A change of representative on a null set affects none of the
constant-convolution statements on locally finite supports. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Metric Filter Topology MeasureTheory
open scoped Pointwise
variable {g f w v : ℝ → ℂ} {S D : Set ℝ} {a b R t σ δ x y : ℝ} {c u : ℂ}
open Module
variable {L M : ℝ}

theorem constant_congr (hw : LocFinite (support w)) (he : g =ᵐ[volume] f)
    (h : Constant g w c) : Constant f w c := by
  letI := hw.countable.to_subtype
  filter_upwards [h,ae_all_iff.mpr fun a : ↥(support w) =>
    (measurePreserving_sub_right volume a.val).quasiMeasurePreserving.ae he] with x hx hh
  rw [← hx,sum,sum]
  refine finsum_congr fun a => ?_
  by_cases ha : w a = 0
  · rw [ha,zero_mul,zero_mul]
  exact congrArg (w a * ·) (hh ⟨a,ha⟩).symm

theorem kernel_version (h : ∃ᵐ x ∂volume, g x ≠ 0)
    (hs : ∃ S : Set ℝ, Bornology.IsBounded S ∧ ∀ᵐ x ∂volume, x ∉ S → g x = 0) :
    ∃ f : Signal, g =ᵐ[volume] f ∧ ∃ R, Kernel f R := by
  obtain ⟨S,hS,hg⟩ := hs
  let f := S.indicator g
  have he : g =ᵐ[volume] f := by
    filter_upwards [hg] with x hx
    by_cases hx' : x ∈ S
    · exact (indicator_of_mem hx' _).symm
    exact (hx hx').trans (indicator_of_notMem hx' _).symm
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball (0:ℝ)).mp hS
  refine ⟨f,he,|R|+1,⟨by positivity,?_,?_⟩⟩
  · apply Subset.trans (show support f ⊆ S from support_indicator_subset)
    exact hR.trans (ball_subset_ball (by linarith [le_abs_self R]))
  exact (h.and_eventually he).mono fun _ H => H.2 ▸ H.1

theorem lemma101_ae (h : ∃ᵐ x ∂volume, g x ≠ 0)
    (hs : ∃ S : Set ℝ, Bornology.IsBounded S ∧ ∀ᵐ x ∂volume, x ∉ S → g x = 0) :
    (∀ w : Signal, w ≠ 0 → FLC (support w) → Controlled w → ∀ c, Constant g w c →
      ∃ t : ℝ, 0 < t ∧ ∃ D : Set ℝ, D.Finite ∧ OnGrid (support w) D t) ∧
    (∀ t : ℝ, 0 < t → ∀ D : Set ℝ, D.Finite →
      ∃ E : Finset ℂ, (∀ z ∈ E, ‖z‖ = 1) ∧
        ∀ w : Signal, Controlled w → OnGrid (support w) D t → ∀ c, Constant g w c →
        ∃ A : ℝ → ℂ → ℂ, ∀ x (n : ℤ), w (x+n*t) = ∑ z ∈ E, A x z * z^n) := by
  obtain ⟨f,he,R,hf⟩ := kernel_version h hs
  constructor
  · exact fun w hn hd hb c hc => finite_grid hf hd hb (constant_congr hd.localfinite he hc) hn
  intro t ht D hd
  obtain ⟨E,hE,hu⟩ := finite_frequencies hf hd ht.ne'
  exact ⟨E,hE,fun w hw hD c hc => hu w hw hD c
    (constant_congr ((grid_local hd ht.ne').mono hD) he hc)⟩

end PlanarTiling.Frequency
