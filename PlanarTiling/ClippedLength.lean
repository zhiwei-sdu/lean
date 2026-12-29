import PlanarTiling.SimpleLength

/-! A bounded endpoint function accounts for the discrepancy
between clipping a translate and counting its centre. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
open Project Shift
variable {A Ω : Region} {F H : Weight} {M : Config} {p : Plane} {S : Set ℝ}
variable {I : Type*} {U V W : Set ℝ}

def pushed (U : Set ℝ) (z : ℝ) : Set ℝ := (fun y => y-z) ⁻¹' U

theorem pushed_meas (hm : MeasurableSet U) (z : ℝ) : MeasurableSet (pushed U z) :=
  hm.preimage (measurable_id.sub_const _)

theorem push_real (hm : MeasurableSet U) (z : ℝ) :
    volume.real (pushed U z) = volume.real U :=
  (measurePreserving_sub_right volume z).measureReal_preimage hm.nullMeasurableSet

theorem push_bounded (hb : Bornology.IsBounded U) (z : ℝ) :
    Bornology.IsBounded (pushed U z) :=
  (hb.add (finite_singleton z).isBounded).subset fun y hy =>
    ⟨y-z,hy,z,mem_singleton _,sub_add_cancel _ _⟩

def cutError (U : Set ℝ) (x z : ℝ) :=
  volume.real (pushed U z ∩ Iio x) - before x z * volume.real U

theorem cut_le (hm : MeasurableSet U) (hb : Bornology.IsBounded U) (x z : ℝ) :
    |cutError U x z| ≤ volume.real U := by
  have h₁ : 0 ≤ volume.real (pushed U z ∩ Iio x) := ENNReal.toReal_nonneg
  have h₂ : volume.real (pushed U z ∩ Iio x) ≤ volume.real U := by
    rw [← push_real hm z]
    exact ENNReal.toReal_mono (push_bounded hb z).measure_lt_top.ne
      (measure_mono inter_subset_left)
  rw [cutError,before,abs_le]
  split <;> constructor <;> linarith

theorem cut_support (hm : MeasurableSet U) (hR : 0 ≤ R) (hb : U ⊆ closedBall 0 R)
    (hz : cutError U x z ≠ 0) : dist z x ≤ R := by
  by_contra! hn
  apply hz
  rw [Real.dist_eq,lt_abs] at hn
  rw [cutError,before]
  rcases hn with h|h
  · have he : pushed U z ∩ Iio x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      have hu := hb hy.1
      rw [mem_closedBall,Real.dist_eq,sub_zero,abs_le] at hu
      linarith [show y < x from hy.2]
    rw [he,if_neg (by linarith : ¬ z < x),zero_mul,sub_zero,measureReal_def,
      measure_empty,ENNReal.toReal_zero]
  have hs : pushed U z ⊆ Iio x := by
    intro y hy
    have hu := hb hy
    rw [mem_closedBall,Real.dist_eq,sub_zero,abs_le] at hu
    exact show y < x by linarith
  rw [inter_eq_self_of_subset_left hs,push_real hm,if_pos (show z < x by linarith),one_mul,sub_self]

theorem clip_eq (hm : MeasurableSet U) (hb : Bornology.IsBounded U)
    (hab : a ≤ b) (z : ℝ) :
    volume.real (Ico a b ∩ pushed U z) =
      spanWeight a b z * volume.real U + (cutError U b z - cutError U a z) := by
  have h₁ : pushed U z ∩ Iio a ⊆ pushed U z ∩ Iio b :=
    inter_subset_inter_right _ (Iio_subset_Iio hab)
  have he : Ico a b ∩ pushed U z = (pushed U z ∩ Iio b) \ (pushed U z ∩ Iio a) := by
    rw [← Iio_diff_Iio]
    ext; simp; tauto
  have hf := (push_bounded hb z).subset (inter_subset_left (t := Iio b))
  rw [he,measureReal_def,measure_diff h₁
    ((pushed_meas hm z).inter measurableSet_Iio).nullMeasurableSet (hf.subset h₁).measure_lt_top.ne,
    ENNReal.toReal_sub_of_le (measure_mono h₁) hf.measure_lt_top.ne]
  simp only [cutError,measureReal_def,spanWeight]
  ring

end PlanarTiling.LineMass
