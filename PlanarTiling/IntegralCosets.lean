import PlanarTiling.PolarWeights

/-! The frequency and coset statements with Bochner integrals, for
a point measure presented by a positive variation and a unit phase. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory LineMass Average Metric
open scoped Pointwise
variable {a b h x : ℝ} {P D : Set ℝ} {u v : ℝ → ℝ} {n : ℕ}
variable {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
variable {p g : Signal} {c : ℂ}

theorem lemma101_measure (hg : ∃ᵐ x ∂volume, g x ≠ 0)
    (hs : ∃ S : Set ℝ, Bornology.IsBounded S ∧ ∀ᵐ x ∂volume, x ∉ S → g x = 0)
    (hp : PhaseOn μ p) (hu : massBound μ) (hd : FLC μ.support) (hn : μ.support.Nonempty)
    (he : IntegralConstant μ p g c) :
    ∃ t : ℝ, 0 < t ∧ ∃ D : Set ℝ, D.Finite ∧ OnGrid μ.support D t := by
  obtain ⟨f,hf,R,hR⟩ := kernel_version hg hs
  have hl := hd.localfinite
  have hw : polar μ p ≠ 0 := by
    intro h
    rw [← polar_support hl hp,h,support_zero] at hn
    exact not_nonempty_empty hn
  have hc := (he.change hl hf).weights hl hR.bdd
  rw [← polar_support hl hp]
  exact (lemma101 hR).1 _ hw (by rwa [polar_support hl hp]) (polar_control hl hp hu) _ hc

theorem lemma101_table (hg : ∃ᵐ x ∂volume, g x ≠ 0)
    (hs : ∃ S : Set ℝ, Bornology.IsBounded S ∧ ∀ᵐ x ∂volume, x ∉ S → g x = 0)
    (ht : 0 < h) (hd : D.Finite) :
    ∃ E : Finset ℂ, (∀ z ∈ E, ‖z‖ = 1) ∧
      ∀ (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] (q : Signal), PhaseOn ν q → massBound ν →
        OnGrid ν.support D h → ∀ d, IntegralConstant ν q g d →
        ∃ A : ℝ → ℂ → ℂ, ∀ x (k : ℤ), polar ν q (x+k*h) = ∑ z ∈ E, A x z * z^k := by
  obtain ⟨f,hf,R,hR⟩ := kernel_version hg hs
  obtain ⟨E,hE,hw⟩ := (lemma101 hR).2 h ht D hd
  refine ⟨E,hE,?_⟩
  intro ν _ q hq hu hv d he
  have hl := (grid_local hd ht.ne').mono (show ν.support ⊆ grid D h from hv)
  exact hw _ (polar_control hl hq hu) (by rwa [polar_support hl hq]) _
    ((he.change hl hf).weights hl hR.bdd)

theorem lemma102_measure (hm : NullMeasurableSet P volume) (hb : Bornology.IsBounded P)
    (hn : 0 < volume P) (ht : 0 < h) (hd : D.Finite) (hw : OnGrid μ.support D h)
    (hp : PhaseOn μ p) (hu : massBound μ) (he : IntegralConstant μ p (lit P) c) :
    ∃ (d : ℕ) (J : Type) (_ : Fintype J) (f : J → ℝ), 0 < d ∧
      Apart f (h/d) ∧ OnGrid μ.support (range f) (h/d) ∧
      (∀ j, ∃ a, IntegralConstant μ ((line (f j) (h/d)).indicator p) (lit P) a) ∧
      ((∃ m : ℕ, volume.real P / (h/d) = (m:ℝ)) ∨
        ∀ x, Tendsto (cesaro (polar μ p) (h/d) x) atTop (𝓝 0)) := by
  have hl : LocFinite μ.support := (grid_local hd ht.ne').mono hw
  have hk : Bornology.IsBounded (support (lit P)) := by rwa [lit_support]
  obtain ⟨d,J,inst,f,hd',ha,hs,hc,hr⟩ := lemma102_ae hm hb hn ht hd
    (by rwa [polar_support hl hp]) (polar_control hl hp hu) (he.weights hl hk)
  rw [polar_support hl hp] at hs
  refine ⟨d,J,inst,f,hd',ha,hs,?_,hr⟩
  intro j
  obtain ⟨a,he'⟩ := hc j
  rw [← polar_restrict] at he'
  exact ⟨a,he'.mono fun x hx => (weighted_integral hl hk _ x).trans hx⟩

end PlanarTiling.Frequency
