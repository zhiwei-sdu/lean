import PlanarTiling.PeriodicRegion

/-! Length of a vertically periodic family of translates in one
half-open window. The period and the vertical offset are arbitrary. -/
noncomputable section
namespace PlanarTiling.Strip
open Set MeasureTheory Function Filter
variable {t : ℝ} {S : Set ℝ}

theorem offset_unique (ht : 0 < t) (y : ℝ) :
    ∃! n : ℤ, y + n*t ∈ Ico 0 t := by
  have hh (n : ℤ) : y + n*t ∈ Ico 0 t ↔ ⌊y/t⌋ = -n := by
    rw [mem_Ico,Int.floor_eq_iff,le_div_iff₀ ht,div_lt_iff₀ ht,Int.cast_neg]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  refine ⟨-⌊y/t⌋,(hh _).mpr (neg_neg _).symm,fun n hn => ?_⟩
  rw [(hh n).mp hn,neg_neg]

def window (S : Set ℝ) (t a : ℝ) (n : ℤ) : Set ℝ :=
  Ico 0 t ∩ (fun y => y-(a+n*t)) ⁻¹' S

theorem window_meas (hs : MeasurableSet S) (t a : ℝ) (n : ℤ) :
    MeasurableSet (window S t a n) :=
  measurableSet_Ico.inter (hs.preimage (measurable_id.sub_const _))

theorem windows (hs : MeasurableSet S) (ht : 0 < t) (a : ℝ) :
    ∑' n : ℤ, volume (window S t a n) = volume S := by
  let W := fun n : ℤ => (fun y => y+(a+n*t)) ⁻¹' window S t a n
  have hm (n : ℤ) : MeasurableSet (W n) :=
    (window_meas hs _ _ _).preimage (measurable_id.add_const _)
  have he (y : ℝ) (n : ℤ) : y ∈ W n ↔ y+a+n*t ∈ Ico 0 t ∧ y ∈ S := by
    simp only [W,window,mem_preimage,mem_inter_iff,add_sub_cancel_right,add_assoc]
  have hd : Pairwise (Disjoint on W) := by
    intro n m hn
    apply disjoint_left.mpr
    exact fun y hy hz => hn ((offset_unique ht (y+a)).unique ((he _ _).mp hy).1 ((he _ _).mp hz).1)
  have hu : (⋃ n : ℤ, W n) = S := by
    ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩
      exact ((he _ _).mp hn).2
    · intro hy
      obtain ⟨n,hn,_⟩ := offset_unique ht (y+a)
      exact ⟨n,(he _ _).mpr ⟨hn,hy⟩⟩
  have h := measure_iUnion (μ := volume) hd hm
  rw [hu] at h
  simpa only [W,measure_preimage_add_right] using h.symm

end PlanarTiling.Strip
