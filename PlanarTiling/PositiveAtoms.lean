import PlanarTiling.UnitMass
import Mathlib.MeasureTheory.Measure.Support

/-! Positive measures with locally finite topological support. For such
measures every support point is an atom. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory LineMass Average Metric
open scoped Pointwise
variable {a b h x : ℝ} {P D : Set ℝ} {u v : ℝ → ℝ} {n : ℕ}
variable {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]

def atom (μ : Measure ℝ) (x : ℝ) := μ.real {x}

theorem atom_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ atom μ x := measureReal_nonneg

theorem atom_support (hl : LocFinite μ.support) : support (atom μ) = μ.support := by
  ext x
  have hx : μ {x} ≠ ⊤ := (finite_singleton x).isBounded.measure_lt_top.ne
  rw [mem_support,atom,ne_eq,measureReal_eq_zero_iff hx,← ne_eq,← pos_iff_ne_zero,
    Measure.mem_support_iff_forall]
  constructor
  · exact fun h U hu => h.trans_le (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hu)))
  intro h
  let A := (μ.support ∩ ball x 1) \ {x}
  have ha : A.Finite := (hl (ball x 1) isBounded_ball).subset (fun _ h => h.1)
  let U := ball x 1 ∩ Aᶜ
  have ho : U ∈ 𝓝 x :=
    inter_mem (ball_mem_nhds _ zero_lt_one)
      (ha.isClosed.isOpen_compl.mem_nhds (by exact fun h => h.2 rfl))
  have hm : μ U ≤ μ {x} := by
    apply measure_mono_ae
    filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy hy'
    exact by_contra fun hne => hy'.2 ⟨⟨hy,hy'.1⟩,hne⟩
  exact (h U ho).trans_le hm

theorem atom_unit (hm : ∃ C : ℝ, ∀ x : ℝ, μ.real (Ico x (x+1)) ≤ C) :
    UnitMass (atom μ) := by
  obtain ⟨C,hC⟩ := hm
  refine ⟨C,fun x s hs => ?_⟩
  simp only [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg,atom,sum_measureReal_singleton]
  exact le_trans (measureReal_mono (s₁ := (↑s : Set ℝ)) (fun a ha => hs a ha) (isBounded_Ico _ _).measure_lt_top.ne)
    (hC x)

theorem atom_tame (hl : LocFinite μ.support)
    (hm : ∃ C : ℝ, ∀ x : ℝ, μ.real (Ico x (x+1)) ≤ C) : Tame (atom μ) :=
  (atom_unit hm).tame (by rwa [atom_support hl])

end PlanarTiling.Frequency
