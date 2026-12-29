import PlanarTiling.SeparateCosets
import PlanarTiling.EssentialKernel

/-! Null-measurable sets give the same coset conclusions as their
bounded Borel representatives. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory
open scoped Pointwise
variable {I : Type} [Fintype I] {K : Type} [Field K]
open Metric
variable {t h R : ℝ} {P D : Set ℝ} {z c : ℂ} {w : Signal} {b : I → ℝ}

theorem lit_congr {Q : Set ℝ} (he : Q =ᵐ[volume] P) : lit Q =ᵐ[volume] lit P := by
  filter_upwards [he] with x hx
  change (x ∈ Q) = (x ∈ P) at hx
  by_cases h : x ∈ Q
  · simp [lit,h,(Iff.of_eq hx).mp h]
  simp [lit,h,mt (Iff.of_eq hx).mpr h]

theorem lemma102_ae (hm : NullMeasurableSet P volume) (hb : Bornology.IsBounded P)
    (hp : 0 < volume P) (ht : 0 < t) (hd : D.Finite) (hw : OnGrid (support w) D t)
    (hu : Controlled w) (he : Constant (lit P) w c) :
    ∃ (d : ℕ) (J : Type) (_ : Fintype J) (u : J → ℝ), 0 < d ∧
      Apart u (t/d) ∧ OnGrid (support w) (range u) (t/d) ∧ Separate P w u (t/d) := by
  obtain ⟨Q,hq,hm',he'⟩ := hm.exists_measurable_subset_ae_eq
  have hl : LocFinite (support w) := (grid_local hd ht.ne').mono hw
  have hp' : 0 < volume Q := by rwa [measure_congr he']
  obtain ⟨d,J,inst,u,hp'',ha,hs,hc,hr⟩ := lemma102 hm' (hb.subset hq) hp' ht hd hw hu
    (constant_congr hl (lit_congr he').symm he)
  refine ⟨d,J,inst,u,hp'',ha,hs,?_,?_⟩
  · intro i
    obtain ⟨D,hD⟩ := hc i
    exact ⟨D,constant_congr ((line_local _ (by positivity : (t/(d:ℝ)) ≠ 0)).mono
      support_indicator_subset) (lit_congr he') hD⟩
  rwa [Measure.real,← measure_congr he']

end PlanarTiling.Frequency
