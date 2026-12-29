import PlanarTiling.Recurrence
import PlanarTiling.ChangePresentation
import PlanarTiling.SimpleRays

/-! Coordinates adapted to a directed line. The transverse coordinate
is exactly the determinant against the direction. -/
noncomputable section
namespace PlanarTiling.Ray
open Set Function MeasureTheory Shift

theorem continuous_det (u : Plane) : Continuous (det u) :=
  (continuous_const.mul continuous_snd).sub (continuous_const.mul continuous_fst)

theorem continuous_det' (u : Plane) : Continuous (fun x => det x u) :=
  (continuous_fst.mul continuous_const).sub (continuous_snd.mul continuous_const)

theorem det_add (u v w : Plane) : det u (v+w) = det u v + det u w := by
  simp only [det,Prod.fst_add,Prod.snd_add]
  ring

theorem det_sub (u v w : Plane) : det u (v-w) = det u v - det u w := by
  simp only [det,Prod.fst_sub,Prod.snd_sub]
  ring

theorem det_smul (u v : Plane) (a : ℝ) : det u (a • v) = a * det u v := by
  simp only [det,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem det_self (u : Plane) : det u u = 0 := by simp [det,mul_comm]

open Classical in
def dual (u : Plane) : Plane :=
  if h : u ≠ 0 then Classical.choose (det_surj u h 1) else 0

theorem dual_spec {u : Plane} (hu : u ≠ 0) : det u (dual u) = 1 := by
  rw [dual,dif_pos hu]
  exact Classical.choose_spec (det_surj u hu 1)

theorem split {u : Plane} (hu : u ≠ 0) (x : Plane) :
    det x (dual u) • u + det u x • dual u = x := by
  have h : det u (dual u) ≠ 0 := (dual_spec hu).symm ▸ one_ne_zero
  simpa only [coords,frame,dual_spec hu,div_one] using frame_coords h x

def sample (p u : Plane) (t y : ℝ) : Plane := p + t • dual u + y • u

def along (p u x : Plane) : ℝ := det (x-p) (dual u)

theorem sample_eq {u : Plane} (hu : u ≠ 0) (p x : Plane) (a : ℝ) :
    sample p u (det u (x-p)) a = x + (a - along p u x) • u := by
  unfold sample along
  rw [sub_smul]
  have he := split hu (x-p)
  calc
    _ = p + (det (x-p) (dual u) • u + det u (x-p) • dual u) +
        (a • u - det (x-p) (dual u) • u) := by abel
    _ = _ := by rw [he]; abel

theorem sample_transverse {u : Plane} (hu : u ≠ 0) (p : Plane) (t y : ℝ) :
    det u (sample p u t y - p) = t := by
  rw [sample,add_assoc,add_sub_cancel_left,det_add,det_smul,dual_spec hu,det_smul,det_self]
  ring

theorem sample_cont (p u : Plane) : Continuous (fun z : Plane => sample p u z.1 z.2) :=
  (continuous_const.add (continuous_fst.smul continuous_const)).add
    (continuous_snd.smul continuous_const)

theorem sample_nulls {u : Plane} (hu : u ≠ 0) (p : Plane) :
    Measure.QuasiMeasurePreserving (fun z : Plane => sample p u z.1 z.2) volume volume := by
  have hd : det (dual u) u ≠ 0 := by
    have e : det (dual u) u = -det u (dual u) := by unfold det; ring
    rw [e,dual_spec hu]
    norm_num
  have ht := (plane_translate (-p)).quasiMeasurePreserving.comp (Change.nulls (coordinatesOf hd))
  have eq : (fun z : Plane => sample p u z.1 z.2) =
      (fun x : Plane => x - -p) ∘ (coordinatesOf hd) := by
    funext z
    change p+z.1 • dual u + z.2 • u = frame (dual u) u z - -p
    rw [frame,sub_neg_eq_add]
    abel
  rw [eq]
  exact ht

end PlanarTiling.Ray
