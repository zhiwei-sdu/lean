import PlanarTiling.StripLabels

/-! Disintegration of a level-one strip equation. All translated
indicators can be changed to a common Borel representative at once. -/
noncomputable section
namespace PlanarTiling.Strip
open Set Function MeasureTheory Filter
variable {ι : Type*} [Countable ι] {Ω V : Region} {U : Set ℝ} {c : ι → Plane}

theorem ae_sections (h : ∀ᵐ p ∂volume, Accounts Ω U c p)
    (he : V =ᶠ[ae volume] Ω) :
    ∀ᵐ x : ℝ ∂volume, ∀ᵐ y : ℝ ∂volume, Accounts V U c (x,y) := by
  have ha : ∀ᵐ p ∂volume, ∀ i, (p-c i ∈ V ↔ p-c i ∈ Ω) := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [(plane_translate (c i)).quasiMeasurePreserving.ae he] with p hp
    exact Iff.of_eq hp
  apply Measure.ae_ae_of_ae_prod (p := Accounts V U c) (μ := volume) (ν := volume)
  rw [← Measure.volume_eq_prod]
  filter_upwards [h,ha] with p hp heq
  simpa only [Accounts,heq] using hp

open Classical in
theorem account_length {x t : ℝ}
    (h : ∀ᵐ y : ℝ ∂volume, Accounts V U c (x,y)) {W : ι → Set ℝ}
    (hm : ∀ i, MeasurableSet (W i))
    (he : ∀ i y, y ∈ W i ↔ y ∈ Ico 0 t ∧ (x,y)-c i ∈ V) :
    ∑' i, volume (W i) = if x ∈ U then ENNReal.ofReal t else 0 := by
  have hd : Pairwise (AEDisjoint volume on W) := by
    intro i j hne
    apply measure_mono_null _ (ae_iff.mp h)
    rintro y ⟨hy,hz⟩ hu
    exact hne (hu.2 i j ((he _ _).mp hy).2 ((he _ _).mp hz).2)
  rw [← measure_iUnion₀ hd (fun i => (hm i).nullMeasurableSet)]
  have hu : (⋃ i, W i) =ᶠ[ae volume] (if x ∈ U then Ico 0 t else (∅ : Set ℝ)) := by
    filter_upwards [h] with y hy
    apply propext
    change y ∈ ⋃ i, W i ↔ y ∈ (if x ∈ U then Ico 0 t else (∅ : Set ℝ))
    rw [mem_iUnion]
    simp only [he,exists_and_left,← hy.1]
    split <;> simp [*]
  rw [measure_congr hu]
  split <;> simp only [Real.volume_Ico,sub_zero,measure_empty]

def height (V : Region) (x : ℝ) : ENNReal := volume (Prod.mk x ⁻¹' V)

theorem height_nonzero (hv : MeasurableSet V) (hp : 0 < volume V) :
    ¬ ∀ᵐ x ∂volume, height V x = 0 := by
  intro h
  exact hp.ne' ((Measure.measure_prod_null (μ := volume) (ν := volume) hv).mpr h)

end PlanarTiling.Strip
