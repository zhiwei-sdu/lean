import PlanarTiling.RowMasks

/-! From total cancellation of signed translates, plus a vacant
strip, to exact cancellation on every individual row. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function
variable {u : Plane} {B F : Config} {A : ℝ}

theorem Axial.row_eq (h : Axial u B) (hb : Bornology.IsBounded (support F))
    (t : ℝ) (x : Plane) :
    act (h.masks t) (orbitKernel F u) x = rowPart u F B t x := by
  have hf (a : Plane) (ha : a ∈ h.centers t) :
      (support fun b => B a * orbitTerm u F x a b).Finite := by
    apply (conv_finite hb h.locally x).subset
    intro b hb
    have he : b-a ∈ AddSubgroup.zmultiples u := by
      by_contra hn
      exact hb (by simp only [orbitTerm,if_neg hn,mul_zero])
    change B b * F (x-b) ≠ 0
    rw [h.inv.congr he]
    simpa only [mem_support,orbitTerm,if_pos he] using hb
  simp only [masks,mask_apply,Int.cast_id,orbitTerm_sum,mul_finsum]
  rw [← finsum_sum_comm _ _ hf]
  simp only [orbitTerm_single h,rowPart,fiberSum]

theorem Axial.row_gap (h : Axial u B) (hb : Bornology.IsBounded (support F))
    (hl : Limited F) (hc : CrossBound (areaMap u) A F) (hz : conv F B = 0)
    (hw : ∀ a, |areaMap u a| ≤ A → B a = 0) (t : ℝ) (x : Plane) :
    rowPart u F B t x = 0 := by
  have he : RowsCancel h.masks (orbitKernel F u) := by
    intro y
    simp only [h.row_eq hb,rowPart_total hb h.locally,hz,Pi.zero_apply]
  have hh : ∀ s, |s| ≤ A → act (h.masks s) (orbitKernel F u) = 0 := by
    intro s hs
    funext y
    rw [h.row_eq hb]
    exact rowPart_zero (fun a ha => hw a (by rwa [ha])) _ _
  rw [← h.row_eq hb,h.masks_graded.gap (kernel_cross hc) (kernel_limited h.ne hb hl) he hh,
    Pi.zero_apply]

end PlanarTiling.Shift
