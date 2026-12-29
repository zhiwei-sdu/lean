import PlanarTiling.ProductClosure
import PlanarTiling.Targets

/-! Convolution commutes with a first difference assuming only
local finiteness of its input. Finite complexity is required later
only of the output of that difference. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Filter Function MeasureTheory
open scoped Pointwise
variable {Ω : Region} {f g : Config} {s : Finset Plane} {v : Plane → Plane} {p : Plane}

theorem local_delta (hl : LocFinite (support f)) (p : Plane) :
    LocFinite (support (act (delta p) f)) := by
  apply (hl.add_finite (show ({(0:Plane),-p} : Region).Finite by simp)).mono
  intro x hx
  rw [mem_support,delta_apply] at hx
  by_cases h : f x = 0
  · have h' : f (x+p) ≠ 0 := fun e => hx (by rw [h,e,sub_self])
    exact ⟨x+p,h',-p,by simp,by abel⟩
  exact ⟨x,h,0,by simp,add_zero x⟩

theorem local_piece (hl : LocFinite (support f)) (s : Finset Plane) (v : Plane → Plane) :
    LocFinite (support (piece f s v)) := by
  induction s using Finset.induction_on with
  | empty => rwa [piece_empty]
  | @insert i s hi ih => rw [piece_insert f v hi]; exact local_delta ih _

theorem Limited.piece (h : Limited f) (s : Finset Plane) (v : Plane → Plane) :
    Limited (Shift.piece f s v) := by
  induction s using Finset.induction_on with
  | empty => rwa [piece_empty]
  | @insert i s hi ih =>
    obtain ⟨B,hB⟩ := ih
    rw [piece_insert f v hi]
    exact ⟨_,delta_bound hB _⟩

theorem conv_local_delta (ha : Admissible Ω) (hl : LocFinite (support f)) (p x : Plane) :
    conv (lamp Ω) (act (delta p) f) x =
      conv (lamp Ω) f x - conv (lamp Ω) f (x+p) := by
  have he : act (delta p) f = f - fun a => f (a+p) := funext (delta_apply p f)
  have ht : LocFinite (support (fun a => f (a+p))) := by
    rw [support_shift]
    apply (hl.add_finite (finite_singleton (-p))).mono
    rintro _ ⟨y,hy,rfl⟩
    exact add_mem_add hy (mem_singleton _)
  rw [he,conv_sub (by rw [lamp_support]; exact ha.1) hl ht,conv_shift]

theorem Solves.difference (h : Solves Ω f g) (ha : Admissible Ω)
    (hl : LocFinite (support f)) (p : Plane) :
    Solves Ω (act (delta p) f) (act (delta p) g) := by
  filter_upwards [h,(plane_translate (-p)).quasiMeasurePreserving.ae h] with x hx hy
  rw [sub_neg_eq_add] at hy
  rw [conv_local_delta ha hl,hx,hy,delta_apply]

theorem Solves.piece (h : Solves Ω f g) (ha : Admissible Ω)
    (hl : LocFinite (support f)) (s : Finset Plane) (v : Plane → Plane) :
    Solves Ω (Shift.piece f s v) (Shift.piece g s v) := by
  induction s using Finset.induction_on with
  | empty => rwa [piece_empty,piece_empty]
  | @insert i s hi ih =>
    rw [piece_insert f v hi,piece_insert g v hi]
    exact ih.difference ha (local_piece hl _ _) _

theorem product_after_delta (ha : Admissible Ω) (hl : LocFinite (support f)) (hb : Limited f)
    (h : Solves Ω f g) (hp : p ≠ 0) (he : act (delta p) g = 0)
    (hf : FLC (support (act (delta p) f))) : ProductZero f := by
  obtain ⟨B,hB⟩ := hb
  apply push_delta hp
  have hd := h.difference ha hl p
  rw [he] at hd
  exact signed_differences ha hf (delta_bound hB _) hd

end PlanarTiling.Shift
