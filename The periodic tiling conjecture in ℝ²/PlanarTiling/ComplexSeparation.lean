import PlanarTiling.FiniteEncoding
import PlanarTiling.LineSeparation
import PlanarTiling.WindowGlue

/-! Separation on a connected interval for measurable functions with
finite complex range, by an integer encoding of the finite sum. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory
open scoped Pointwise
variable {I : Type} [Fintype I] {K : Type} [Field K]
open Metric Shift
variable {F : I → ℝ → ℂ} {t : ℕ → I → ℝ} {R : ℝ} {c : ℂ} {U : Set ℂ}
    {l : Filter ℕ} [l.NeBot]

theorem separate_codes {G : I → ℝ → ℤ} {B : ℕ} {d : ℤ}
    (hm : ∀ i, Measurable (G i)) (hb : ∀ i x, (G i x).natAbs ≤ B)
    (hl : ∀ i, Tendsto (fun k => t k i) l (𝓝 0)) (hi : ∀ᶠ k in l, Injective (t k))
    (he : ∀ᶠ k in l, ∀ᵐ x ∂volume, x ∈ ball (0:ℝ) R → ∑ j, G j (x+t k j) = d)
    (i : I) : ConstantOn volume (ball (0:ℝ) R) (G i) := by
  classical
  apply constant_glue (by rw [Real.ball_eq_Ioo]; exact isPreconnected_Ioo)
  intro p hp
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp isOpen_ball p hp
  have hx : ∀ᶠ k in l, ∀ᵐ x ∂volume, x ∈ ball p r → ∑ j, G j (x+t k j) = d :=
    he.mono fun _ hk => hk.mono fun _ hx hx' => hx (hs hx')
  obtain ⟨s,hsp,ht⟩ := separate_line hr hm hb hl hi (fun _ => d) hx
  exact ⟨s,hsp,ht i⟩

theorem separate_complex (hR : 0 < R) (hm : ∀ i, Measurable (F i))
    (hu : U.Finite) (hf : ∀ i x, F i x ∈ U)
    (hl : ∀ i, Tendsto (fun k => t k i) l (𝓝 0)) (hi : ∀ᶠ k in l, Injective (t k))
    (he : ∀ᶠ k in l, ∀ᵐ x ∂volume, x ∈ ball (0:ℝ) R → ∑ j, F j (x+t k j) = c)
    (i : I) : ∃ d : ℂ, ∀ᵐ x ∂volume, x ∈ ball (0:ℝ) R → F i x = d := by
  obtain ⟨g,r,hg,hr⟩ := encode (hu.insert c)
  let G := fun j x => g (F j x)
  have hm' (j : I) : Measurable (G j) := measurable_code hu g (hm j) (hf j)
  obtain ⟨B,hB⟩ := (hu.image fun z => (g z).natAbs).bddAbove
  have hb (j : I) (x : ℝ) : (G j x).natAbs ≤ B := hB ⟨_,hf j x,rfl⟩
  have he' : ∀ᶠ k in l, ∀ᵐ x ∂volume, x ∈ ball (0:ℝ) R → ∑ j, G j (x+t k j) = g c := by
    filter_upwards [he] with k hk
    filter_upwards [hk] with x hx h
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_sum,hr c (mem_insert _ _),← hx h,map_sum]
    exact Finset.sum_congr rfl fun j _ => hr _ (mem_insert_of_mem _ (hf j _))
  obtain ⟨a,ha⟩ := separate_codes hm' hb hl hi he' i
  obtain ⟨x,hx,hx'⟩ := ((frequently_ae_iff.mpr
    (measure_ball_pos volume (0:ℝ) hR).ne').and_eventually ha).exists
  refine ⟨F i x,?_⟩
  filter_upwards [ha] with y hy hy'
  exact hg (mem_insert_of_mem _ (hf i y)) (mem_insert_of_mem _ (hf i x))
    ((hy hy').trans (hx' hx).symm)

end PlanarTiling.Frequency
