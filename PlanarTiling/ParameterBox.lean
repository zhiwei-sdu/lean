import PlanarTiling.TransverseCoordinates
import PlanarTiling.LabelLoss

/-! Test parameters run in independent half-open intervals. Each
coordinate has a definite amount of freedom. -/
noncomputable section
namespace PlanarTiling.Ray
open Set Function MeasureTheory Filter Topology Metric Shift
variable {I : Type*}

def box (I : Type*) (a : ℝ) : Set (I → ℝ) := univ.pi (fun _ => Ico 0 a)

theorem box_mem {a : ℝ} {z : I → ℝ} : z ∈ box I a ↔ ∀ i, z i ∈ Ico 0 a :=
  ⟨fun h i => h i (mem_univ _),fun h i _ => h i⟩

section
variable [Fintype I]

theorem box_meas (a : ℝ) : MeasurableSet (box I a) := by
  have he : box I a = ⋂ i, (fun z : I → ℝ => z i) ⁻¹' Ico 0 a := by
    ext z
    rw [box_mem,mem_iInter]
    rfl
  rw [he]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (measurable_pi_apply i)

theorem volume_box (a : ℝ) :
    volume (box I a) = (ENNReal.ofReal a) ^ Fintype.card I := by
  change Measure.pi (fun _ : I => volume) (box I a) = _
  rw [box,Measure.pi_pi]
  simp only [Real.volume_Ico,sub_zero,Finset.prod_const,Finset.card_univ]

def floorMass (I : Type*) [Fintype I] (a : ℝ) : ENNReal :=
  (ENNReal.ofReal a / 4) ^ Fintype.card I

theorem floorMass_pos {a : ℝ} (ha : 0 < a) : 0 < floorMass I a := by
  unfold floorMass
  exact pos_iff_ne_zero.mpr (pow_ne_zero _
    (ENNReal.div_pos (ENNReal.ofReal_pos.mpr ha).ne' (by simp)).ne')

theorem lower_box {a : ℝ} {D : I → Set ℝ}
    (hd : ∀ i, ENNReal.ofReal a / 4 ≤ volume (D i)) :
    floorMass I a ≤ volume (univ.pi D) := by
  change _ ≤ Measure.pi (fun _ : I => volume) (univ.pi D)
  rw [Measure.pi_pi]
  simpa only [floorMass,Finset.prod_const,Finset.card_univ] using
    (Finset.prod_le_prod' (s := Finset.univ) fun i _ => hd i)

end

def component (u : I → Plane) (p x : Plane) : I → ℝ := fun i => along p (u i) x

theorem component_cont (u : I → Plane) (p : Plane) : Continuous (component u p) :=
  continuous_pi fun i => (continuous_det' (dual (u i))).comp (continuous_id.sub continuous_const)

theorem component_self (u : I → Plane) (p : Plane) : component u p p = 0 := by
  funext i
  simp [component,along,det]

def offset (u : I → Plane) (T : Finset I) (a : I → ℝ) : Plane := ∑ i ∈ T, a i • u i

theorem offset_cont (u : I → Plane) (T : Finset I) : Continuous (offset u T) :=
  continuous_finset_sum T fun i _ => (continuous_apply i).smul continuous_const

theorem offset_add (u : I → Plane) (T : Finset I) (a b : I → ℝ) :
    offset u T (a+b) = offset u T a + offset u T b := by
  simp only [offset,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem offset_sub (u : I → Plane) (T : Finset I) (a b : I → ℝ) :
    offset u T (a-b) = offset u T a - offset u T b := by
  simp only [offset,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]

end PlanarTiling.Ray
