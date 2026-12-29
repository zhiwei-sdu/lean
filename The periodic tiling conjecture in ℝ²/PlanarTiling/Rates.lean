import PlanarTiling.Indexed
import PlanarTiling.Saturation
import PlanarTiling.Rationalize
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Normalizing the lattice family. Rates are measured in the common
horizontal and vertical units. Different rates are irrational modulo one. -/
noncomputable section
namespace PlanarTiling
open Set MeasureTheory

structure Rates (I : Type) where
  u : Plane
  w : Plane
  hd : det u w ≠ 0
  s : I → ℝ
  apart : ∀ i j, i ≠ j → ∀ q : ℚ, s i - s j ≠ (q:ℝ)

namespace Rates
variable {I : Type} (B : Rates I) {D : I → Type} (d : ∀ i, D i → Plane)

abbrev Label {I : Type} (D : I → Type) := Σ i, D i

def v (i : I) := B.w + B.s i • B.u

def node (i : I) (z : ℤ × ℤ) := z.1 • B.u + z.2 • B.v i

def points (q : Label D × ℤ × ℤ) := d q.1.1 q.1.2 + B.node q.1.1 q.2

def layer (Ω : Region) (i : I) : Region := {x | ∃ z, x - B.node i z ∈ Ω}

def strip (Ω : Region) (i : I) : Region :=
  {x | ∃ j, x - d i j ∈ B.layer Ω i}

theorem det_v (i : I) : det B.u (B.v i) ≠ 0 := by
  convert B.hd using 1
  simp only [det,v,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem node_add (i : I) (a b : ℤ × ℤ) :
    B.node i (a+b) = B.node i a + B.node i b := by
  simp only [node,Prod.fst_add,Prod.snd_add,add_zsmul]
  ac_rfl

theorem node_sub (i : I) (a b : ℤ × ℤ) :
    B.node i (a-b) = B.node i a - B.node i b := by
  rw [eq_sub_iff_add_eq,← node_add,sub_add_cancel]

theorem layer_mem (Ω : Region) (i : I) (x : Plane) (a : ℤ × ℤ) :
    x - B.node i a ∈ B.layer Ω i ↔ x ∈ B.layer Ω i := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨a+b,by rwa [node_add,sub_add_eq_sub_sub]⟩
  · rintro ⟨b,h⟩
    exact ⟨b-a,by rwa [node_sub,show x-B.node i a-(B.node i b-B.node i a) = x-B.node i b by abel]⟩

theorem strip_mem (Ω : Region) (i : I) (x : Plane) (a : ℤ × ℤ) :
    x - B.node i a ∈ B.strip d Ω i ↔ x ∈ B.strip d Ω i := by
  change (∃ j, x-B.node i a-d i j ∈ B.layer Ω i) ↔ ∃ j, x-d i j ∈ B.layer Ω i
  simp only [sub_right_comm x (B.node i a),layer_mem]

theorem layer_meas {Ω : Region} (hm : NullMeasurableSet Ω volume) (i : I) :
    NullMeasurableSet (B.layer Ω i) volume := by
  have he : B.layer Ω i = ⋃ z, (fun x => x-B.node i z) ⁻¹' Ω := by
    ext x
    simp only [layer,mem_setOf_eq,mem_iUnion,mem_preimage]
  rw [he]
  exact .iUnion fun z => hm.preimage (plane_translate _).quasiMeasurePreserving

theorem strip_meas [∀ i, Fintype (D i)] {Ω : Region} (hm : NullMeasurableSet Ω volume) (i : I) :
    NullMeasurableSet (B.strip d Ω i) volume := by
  have he : B.strip d Ω i = ⋃ j, (fun x => x-d i j) ⁻¹' B.layer Ω i := by
    ext x
    simp only [strip,mem_setOf_eq,mem_iUnion,mem_preimage]
  rw [he]
  exact .iUnion fun j => (B.layer_meas hm _).preimage (plane_translate _).quasiMeasurePreserving

theorem at_label {Ω : Region} (x : Plane) (i : I) (j : D i) :
    x - d i j ∈ B.layer Ω i ↔ ∃ z, x - B.points d (⟨i,j⟩,z) ∈ Ω := by
  simp only [layer,mem_setOf_eq,points,sub_add_eq_sub_sub]

def Select (Ω : Region) : Prop :=
  ∀ᵐ x ∂volume, ∃! q : Label D, x - d q.1 q.2 ∈ B.layer Ω q.1

theorem select_of_indexed {Ω : Region} (h : Indexed Ω (B.points d)) : B.Select d Ω := by
  filter_upwards [h] with x hx
  obtain ⟨⟨⟨i,j⟩,z⟩,hy,hu⟩ := hx
  refine ⟨⟨i,j⟩,(B.at_label d x i j).mpr ⟨z,hy⟩,?_⟩
  rintro ⟨k,l⟩ hl
  obtain ⟨w,hw⟩ := (B.at_label d x k l).mp hl
  exact congrArg Prod.fst (hu (⟨k,l⟩,w) hw)

theorem within {Ω : Region} (h : Indexed Ω (B.points d)) (i : I) (j : D i) :
    ∀ᵐ x ∂volume, ∀ a b, x-B.node i a ∈ Ω → x-B.node i b ∈ Ω → a = b := by
  have hx := (plane_translate (-d i j)).quasiMeasurePreserving.ae h
  filter_upwards [hx] with x hu a b ha hb
  have hq (z) (hz : x-B.node i z ∈ Ω) :
      x- -d i j-B.points d (⟨i,j⟩,z) ∈ Ω := by
    simpa only [points,sub_add_eq_sub_sub,sub_neg_eq_add,add_sub_cancel_right] using hz
  exact congrArg Prod.snd (hu.unique (hq a ha) (hq b hb))

theorem reassemble [Fintype I] [∀ i, Fintype (D i)]
    {Ω : Region} (h : Indexed Ω (B.points d)) (d' : ∀ i, D i → Plane)
    (h' : B.Select d' Ω) : Indexed Ω (B.points d') := by
  have hw : ∀ᵐ x ∂volume, ∀ q : Label D, ∀ a b, x-d' q.1 q.2-B.node q.1 a ∈ Ω →
      x-d' q.1 q.2-B.node q.1 b ∈ Ω → a = b := by
    rw [ae_all_iff]
    intro q
    exact (plane_translate _).quasiMeasurePreserving.ae (B.within d h q.1 q.2)
  filter_upwards [h',hw] with x hx hx'
  obtain ⟨⟨i,j⟩,hj,hu⟩ := hx
  obtain ⟨a,ha⟩ := (B.at_label d' x i j).mp hj
  refine ⟨(⟨i,j⟩,a),ha,?_⟩
  rintro ⟨q,b⟩ hb
  have hq : q = ⟨i,j⟩ := hu q ((B.at_label d' x q.1 q.2).mpr ⟨b,hb⟩)
  subst q
  exact Prod.ext rfl (hx' ⟨i,j⟩ b a
    (by simpa only [points,sub_add_eq_sub_sub] using hb)
    (by simpa only [points,sub_add_eq_sub_sub] using ha))

end Rates
end PlanarTiling
