import PlanarTiling.Targets
import PlanarTiling.FrequentValue
import PlanarTiling.ParameterRange

/-! Choose independent parameters simultaneously for two base
points. The product of the coordinate masses is larger than the
combined mass of the two exceptional sets. -/
noncomputable section
namespace PlanarTiling.Ray
open Set Filter MeasureTheory Function Shift
variable {I : Type*} [Fintype I] {p x y : Plane} {s : Finset I} {u : I → Plane}
    {f : Config} {a : ℝ}

theorem Good.common (hx : Good p s u f a x) (hy : Good p s u f a y)
    {D : I → Set ℝ} (hd : ∀ i, ENNReal.ofReal a / 4 ≤ volume (D i))
    (hq : ∀ i, D i ⊆ Ico 0 a) :
    ∃ z ∈ univ.pi D, z ∉ bad p s u f a x ∧ z ∉ bad p s u f a y ∧
      test s u f (z-component u p x) x = 0 ∧ test s u f (z-component u p y) y = 0 := by
  have hh : volume (bad p s u f a x ∪ bad p s u f a y) < volume (univ.pi D) := by
    apply lt_of_lt_of_le _ (lower_box hd)
    refine lt_of_le_of_lt (measure_union_le _ _) ?_
    exact (ENNReal.add_lt_add_of_lt_of_le hy.1.ne_top hx.1 hy.1.le).trans_eq (ENNReal.add_halves _)
  by_contra he
  apply hh.not_ge
  apply measure_mono_ae
  filter_upwards [hx.2,hy.2] with z hz hz' hd'
  have hzq : z ∈ box I a := box_mem.mpr (fun i => hq i (hd' i (mem_univ i)))
  by_contra hn
  exact he ⟨z,hd',fun h => hn (Or.inl h),fun h => hn (Or.inr h),hz hzq,hz' hzq⟩

def compareAt (p w u : Plane) (f : Config) (t y : ℝ) : ℤ :=
  f (sample p u t y) - f (sample p u (det u (w-p)) y)

theorem compareAt_bound (hb : Binary f) (p w u : Plane) (t y : ℝ) :
    (compareAt p w u f t y).natAbs ≤ 1 := by
  unfold compareAt
  have h := hb (sample p u t y)
  have h' := hb (sample p u (det u (w-p)) y)
  omega

def label (p w u : Plane) (f : Config) (a : ℝ) : ℝ → ℤ :=
  frequentValue (compareAt p w u f) a

theorem label_meas (p w u : Plane) (hm : Measurable f) (a : ℝ) :
    Measurable (label p w u f a) := by
  apply frequentValue_meas
  exact (hm.comp (sample_cont p u).measurable).sub
    (hm.comp ((sample_cont p u).comp (continuous_const.prodMk continuous_snd)).measurable)

end PlanarTiling.Ray
