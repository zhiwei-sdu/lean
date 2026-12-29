import PlanarTiling.AtomicIntegral

/-! A locally finite complex point measure is represented by its positive
variation and the unit phase at each atom. The variation may be infinite
on the whole line. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory LineMass Average Metric
open scoped Pointwise
variable {a b h x : ℝ} {P D : Set ℝ} {u v : ℝ → ℝ} {n : ℕ}
variable {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
variable {p g : Signal} {c : ℂ}

def PhaseOn (μ : Measure ℝ) (p : Signal) := ∀ y ∈ μ.support, ‖p y‖ = 1

def massBound (μ : Measure ℝ) := ∃ C : ℝ, ∀ y : ℝ, μ.real (Ico y (y+1)) ≤ C

def polar (μ : Measure ℝ) (p : Signal) : Signal := fun y => (atom μ y : ℂ) * p y

def IntegralConstant (μ : Measure ℝ) (p g : Signal) (c : ℂ) :=
  ∀ᵐ x ∂volume, (∫ y, p y * g (x-y) ∂μ) = c

theorem polar_norm (hl : LocFinite μ.support) (hp : PhaseOn μ p) (y : ℝ) :
    ‖polar μ p y‖ = ‖atom μ y‖ := by
  rw [polar,norm_mul,Complex.norm_real]
  by_cases hy : y ∈ μ.support
  · rw [hp y hy,mul_one]
  rw [← atom_support hl] at hy
  rw [notMem_support.mp hy,norm_zero,zero_mul]

theorem polar_support (hl : LocFinite μ.support) (hp : PhaseOn μ p) :
    support (polar μ p) = μ.support := by
  rw [← atom_support hl]
  ext y
  rw [mem_support,mem_support,← norm_ne_zero_iff,polar_norm hl hp,norm_ne_zero_iff]

theorem polar_control (hl : LocFinite μ.support) (hp : PhaseOn μ p) (hu : massBound μ) :
    Controlled (polar μ p) := by
  apply UnitMass.control
  obtain ⟨C,hC⟩ := atom_unit hu
  exact ⟨C,fun x s hs => by simp only [polar_norm hl hp]; exact hC x s hs⟩

theorem IntegralConstant.weights (he : IntegralConstant μ p g c) (hl : LocFinite μ.support)
    (hb : Bornology.IsBounded (support g)) : Constant g (polar μ p) c :=
  he.mono fun x hx => (weighted_integral hl hb p x).symm.trans hx

omit [IsLocallyFiniteMeasure μ] in
theorem IntegralConstant.change {f : Signal} (he : IntegralConstant μ p g c)
    (hl : LocFinite μ.support) (hf : g =ᵐ[volume] f) : IntegralConstant μ p f c := by
  letI := hl.countable.to_subtype
  filter_upwards [he,ae_all_iff.mpr fun y : ↥(μ.support) =>
    (measurePreserving_sub_right volume y.val).quasiMeasurePreserving.ae hf] with x hx ht
  refine Eq.trans (integral_congr_ae ?_) hx
  filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy
  exact congrArg (p y * ·) (ht ⟨y,hy⟩).symm

theorem polar_restrict (μ : Measure ℝ) (p : Signal) (S : Set ℝ) :
    polar μ (S.indicator p) = S.indicator (polar μ p) := by
  funext y
  exact (indicator_mul_right S (fun y => (atom μ y : ℂ)) p).symm

end PlanarTiling.Frequency
