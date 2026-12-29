import PlanarTiling.PolarWeights

/-! Work with signed differences on bounded Borel sets. This avoids
subtracting two infinite masses on unbounded sets. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory LineMass Average Metric
open scoped Pointwise
variable {a b h x : ℝ} {P D : Set ℝ} {u v : ℝ → ℝ} {n : ℕ}
variable {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
open Project

def stepSet (b : ℝ) (P : Set ℝ) := (fun x => x+b) ⁻¹' P

def signedDiff (μ : Measure ℝ) (b : ℝ) : ℕ → Set ℝ → ℝ
  | 0, S => μ.real S
  | n+1, S => signedDiff μ b n S - signedDiff μ b n (stepSet b S)

def total (u : ℝ → ℝ) (P : Set ℝ) := ∑ᶠ y, u y * light P y

theorem total_finite (hl : LocFinite (support u)) (hs : Bornology.IsBounded P) :
    (support fun y => u y * light P y).Finite := by
  apply (hl _ hs).subset
  intro y hy
  exact ⟨left_ne_zero_of_mul hy,by rw [← light_support P]; exact right_ne_zero_of_mul hy⟩

theorem total_atom (hl : LocFinite μ.support) (hs : Bornology.IsBounded P)
    (hm : MeasurableSet P) : total (atom μ) P = μ.real P := by
  have hh : (light P) = P.indicator (1 : ℝ → ℝ) := by
    funext x
    by_cases h : x ∈ P <;> simp [light,h]
  have hf : Bornology.IsBounded (support (light P)) := by rwa [light_support]
  rw [← integral_indicator_one hm,← hh,atomic_integral hl hf]
  rfl

theorem total_jump (h : Tame u) (hs : Bornology.IsBounded P) (b : ℝ) :
    total (LineMass.jump (-b) u) P = total u P - total u (stepSet b P) := by
  simp only [total,LineMass.jump,sub_mul]
  rw [finsum_sub_distrib (total_finite h.1 hs) (total_finite (h.shift (-b)).1 hs)]
  congr 1
  refine finsum_eq_of_bijective _ (Equiv.addRight (-b)).bijective (fun x => ?_)
  change u (x + -b) * light P x = u (x + -b) * light (stepSet b P) (x + -b)
  have he : x + -b ∈ stepSet b P ↔ x ∈ P := by simp [stepSet]
  by_cases hy : x ∈ P
  · rw [light_on hy,light_on (he.mpr hy)]
  rw [light_off hy,light_off (mt he.mp hy)]

theorem signedDiff_eq (hl : LocFinite μ.support) (ht : massBound μ)
    (hs : Bornology.IsBounded P) (hm : MeasurableSet P) (b : ℝ) (n : ℕ) :
    signedDiff μ b n P = total (diff b n (atom μ)) P := by
  induction n generalizing P with
  | zero => exact (total_atom hl hs hm).symm
  | succ n ih =>
    have hs' : Bornology.IsBounded (stepSet b P) :=
      (hs.sub (finite_singleton b).isBounded).subset fun y hy =>
        ⟨y+b,hy,b,mem_singleton _,add_sub_cancel_right _ _⟩
    have hm' := hm.preimage (measurable_add_const b)
    rw [signedDiff,ih hs hm,ih hs' hm',diff_next,total_jump (diff_tame (atom_tame hl ht) _ _) hs]

end PlanarTiling.Frequency
