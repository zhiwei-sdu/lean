import PlanarTiling.DiagonalMatch

/-! Lemma 7.1 in terms of vague convergence of unlabelled counting
measures, one actual subsequence, and convolution with each class. -/
noncomputable section
namespace PlanarTiling.Vague
open Set Function Metric Filter Topology MeasureTheory Shift Sites
open scoped Pointwise
variable {A B Ω : Region} {p q : Plane} {r : ℝ}
variable {f g : Config} {X : Type*} {l : Filter X} {C : X → Region}
  {m : X → ↥A → Plane} {u : Ultrafilter X}

def classSet {K : Type*} (c : ↥A → K) (k : K) : Region :=
  {p | ∃ hp : p ∈ A, c ⟨p,hp⟩ = k}

theorem paint_counts {K : Type*} (hc : Covers Ω A) (c : ↥A → K) :
    ∀ᵐ x ∂volume, ∀ k, conv (lamp Ω) (lamp (classSet c k)) x = paint Ω c k x := by
  filter_upwards [hc.2] with x hx k
  obtain ⟨a,⟨ha,hx'⟩,hu⟩ := hx
  have he : a ∈ classSet c k ↔ x ∈ lit Ω c k := by
    constructor
    · rintro ⟨ha,hk⟩
      exact ⟨⟨a,ha⟩,hk,hx'⟩
    rintro ⟨⟨b,hb⟩,hk,hb'⟩
    obtain rfl := hu b ⟨hb,hb'⟩
    exact ⟨hb,hk⟩
  rw [conv,finsum_eq_single _ a,lamp_on hx',mul_one,paint]
  · by_cases hm : a ∈ classSet c k
    · rw [lamp_on hm,lamp_on (he.mp hm)]
    rw [lamp_off hm,lamp_off (mt he.mpr hm)]
  intro b hb
  by_cases hm : b ∈ classSet c k
  · obtain ⟨hb',_⟩ := hm
    rw [lamp_off (show x-b ∉ Ω from fun h => hb (hu _ ⟨hb',h⟩)),mul_zero]
  rw [lamp_off hm,zero_mul]

theorem parallel_counts {K : Type*} {c : ↥A → K} {d : Plane}
    (hc : Covers Ω A) (h : ParallelPaint Ω c d) :
    ∀ z, det d z = 0 → ∀ᵐ x ∂volume, ∀ k, conv (lamp Ω) (lamp (classSet c k)) x =
      conv (lamp Ω) (lamp (classSet c k)) (x+z) := by
  intro z hz
  have he := paint_counts hc c
  filter_upwards [he,(plane_translate (-z)).quasiMeasurePreserving.ae he,h z hz]
    with x h₁ h₂ h₃ k
  rw [sub_neg_eq_add] at h₂
  rw [h₁ k,h₂ k,h₃ k]

theorem lemma71_sequence {D : ℕ → Region} (ha : Admissible Ω) (hA : Covers Ω A)
    (hc : ∀ n, Covers Ω (D n))
    (ht : Tendsto (fun i => count (D i)) atTop (𝓝 (count A))) :
    ∃ (m : ℕ → ↥A → Plane) (σ : ℕ → ℕ), Tracks atTop A D m ∧ StrictMono σ ∧
      Clean atTop (m ∘ σ) ∧ ∃ d ≠ 0,
      (∀ z, det d z = 0 → ∀ᵐ x ∂volume, ∀ k,
        conv (lamp Ω) (lamp (classSet (color atTop (m ∘ σ)) k)) x =
          conv (lamp Ω) (lamp (classSet (color atTop (m ∘ σ)) k)) (x+z)) ∧
      ∀ s : Finset ↥A, ∀ᶠ n in atTop, ∀ a ∈ s, ∀ b ∈ s,
        det d ((m (σ n) a-a.val) - (m (σ n) b-b.val)) = 0 := by
  obtain ⟨m,σ,H,hσ,H',he⟩ := match_and_thin ha hA hc ht
  obtain ⟨d,hd,hp,hf⟩ := lemma71 H' ha (Eventually.of_forall (fun n => hc (σ n))) he
  exact ⟨m,σ,H,hσ,he,d,hd,parallel_counts hA hp,hf⟩

end PlanarTiling.Vague
