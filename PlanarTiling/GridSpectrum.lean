import PlanarTiling.BoundedSpectrum
import PlanarTiling.ProjectionFLC

/-! The list can be fixed before the convolving signal is chosen. Each
individual frequency component is itself a convolution solution. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Metric Filter Topology MeasureTheory
open scoped Pointwise
variable {g f w v : ℝ → ℂ} {S D : Set ℝ} {a b R t σ δ x y : ℝ} {c u : ℂ}
open Module
variable {L M : ℝ}

def grid (D : Set ℝ) (t : ℝ) : Set ℝ := {x | ∃ b ∈ D, ∃ n : ℤ, x = b + n*t}

theorem grid_local (hd : D.Finite) (ht : t ≠ 0) : LocFinite (grid D t) :=
  (flc_of_residues ht ⟨D,hd,fun _ h => h⟩).localfinite

theorem grid_shift {x : ℝ} (h : x+t ∈ grid D t) : x ∈ grid D t := by
  obtain ⟨b,hb,n,hn⟩ := h
  refine ⟨b,hb,n-1,?_⟩
  push_cast
  linarith

theorem move_solution (hg : Kernel g R) (hd : LocFinite (grid D t))
    (w : Signal) (hw : w ∈ solutions hg hd) : move t w ∈ solutions hg hd := by
  obtain ⟨hs,⟨M,hm⟩,c,hc⟩ := (mem_solutions hg hd).mp hw
  exact (mem_solutions hg hd).mpr
    ⟨fun x hx => grid_shift (hs (show x+t ∈ support w from hx)),⟨M,fun x => hm (x+t)⟩,c,hc.shift t⟩

theorem decompose (hg : Kernel g R) (hd : D.Finite) (ht : t ≠ 0) :
    ∃ E : Finset ℂ, (∀ z ∈ E, ‖z‖ = 1) ∧
      ∀ w : Signal, Controlled w → OnGrid (support w) D t → ∀ c, Constant g w c →
      ∃ v : ℂ → Signal, (∀ z, Mode (v z) t z ∧ OnGrid (support (v z)) D t ∧
        Controlled (v z) ∧ ∃ d, Constant g (v z) d) ∧ (∑ z ∈ E, v z) = w := by
  classical
  have hl := grid_local hd ht
  let V := solutions hg hl
  letI : FiniteDimensional ℂ V := finite_solutions hg hl
  let T : End ℂ V := (move t).restrict (move_solution hg hl)
  have hT : Acts T t := fun _ _ => rfl
  have hb (w : V) : Controlled w.val := ((mem_solutions hg hl).mp w.property).2.1
  let E := (spectrum_finite T).toFinset
  have hE (z : ℂ) : z ∈ E ↔ T.HasEigenvalue z := Set.Finite.mem_toFinset _
  refine ⟨E,fun z hz => unit_spectrum hT hb ((hE z).mp hz),?_⟩
  intro w hw hs c hc
  let u : V := ⟨w,(mem_solutions hg hl).mpr ⟨hs,hw,c,hc⟩⟩
  obtain ⟨f,hf,he⟩ := split_spectrum hT hb E hE u
  refine ⟨fun z => (f z).val,fun z => ⟨mode_of_eigen hT (hf z),
    (mem_solutions hg hl).mp (f z).property⟩,?_⟩
  have h := congrArg V.subtype he
  rw [map_sum] at h
  exact h

theorem finite_frequencies (hg : Kernel g R) (hd : D.Finite) (ht : t ≠ 0) :
    ∃ E : Finset ℂ, (∀ z ∈ E, ‖z‖ = 1) ∧
      ∀ w : Signal, Controlled w → OnGrid (support w) D t → ∀ c, Constant g w c →
      ∃ A : ℝ → ℂ → ℂ, ∀ x (n : ℤ), w (x+n*t) = ∑ z ∈ E, A x z * z^n := by
  obtain ⟨E,hE,h⟩ := decompose hg hd ht
  refine ⟨E,hE,?_⟩
  intro w hw hs c hc
  obtain ⟨v,hv,rfl⟩ := h _ hw hs _ hc
  refine ⟨fun x z => v z x,fun x n => ?_⟩
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [(hv z).1.orbit (norm_pos_iff.mp (by rw [hE z hz]; norm_num)) x n,mul_comm]

theorem lemma101 (hg : Kernel g R) :
    (∀ w : Signal, w ≠ 0 → FLC (support w) → Controlled w → ∀ c, Constant g w c →
      ∃ t : ℝ, 0 < t ∧ ∃ D : Set ℝ, D.Finite ∧ OnGrid (support w) D t) ∧
    (∀ t : ℝ, 0 < t → ∀ D : Set ℝ, D.Finite →
      ∃ E : Finset ℂ, (∀ z ∈ E, ‖z‖ = 1) ∧
        ∀ w : Signal, Controlled w → OnGrid (support w) D t → ∀ c, Constant g w c →
        ∃ A : ℝ → ℂ → ℂ, ∀ x (n : ℤ), w (x+n*t) = ∑ z ∈ E, A x z * z^n) :=
  ⟨fun _ hn hd hb _ h => finite_grid hg hd hb h hn,
    fun _ ht _ hd => finite_frequencies hg hd ht.ne'⟩

end PlanarTiling.Frequency
