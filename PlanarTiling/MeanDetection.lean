import PlanarTiling.ZeroMeanNorm

/-! A finite sum of unit modes is determined by its mean absolute
values. Eliminate one frequency at a time instead of expanding squares. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory LineMass Average Metric
open scoped Pointwise
variable {a b h x : ℝ} {P D : Set ℝ} {u v : ℝ → ℝ} {n : ℕ}
variable {z : ℂ} {w g : Signal}

open scoped Classical

theorem eliminate_mode {E : Finset ℂ} {V : ℂ → Signal} (hz : z ∉ E)
    (hf : ∀ a ∈ insert z E, Mode (V a) h a) :
    (fun y => (∑ a ∈ insert z E, V a) (y+h)) -
      (fun y => z * (∑ a ∈ insert z E, V a) y) =
    ∑ a ∈ E, (fun y => (a-z) * V a y : Signal) := by
  funext x
  simp only [Pi.sub_apply,Finset.sum_apply,Finset.sum_insert hz]
  rw [hf z (Finset.mem_insert_self _ _),mul_add,add_sub_add_left_eq_sub,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a ha => by rw [sub_mul,hf a (Finset.mem_insert_of_mem ha)]

theorem finite_detection {E : Finset ℂ} {V : ℂ → Signal}
    (he : ∀ z ∈ E, ‖z‖ = 1) (hf : ∀ z ∈ E, Mode (V z) h z)
    (hw : Negligible h (∑ z ∈ E, V z)) : ∑ z ∈ E, V z = 0 := by
  classical
  induction E using Finset.induction_on generalizing V with
  | empty => exact Finset.sum_empty
  | @insert z E hz ih =>
    have h1 := he z (Finset.mem_insert_self _ _)
    have h2 := (hw.shift h).sub (hw.scale h1)
    rw [eliminate_mode hz hf] at h2
    have hm (a : ℂ) (ha : a ∈ E) : Mode (fun y => (a-z)*V a y) h a := by
      intro y
      change (a-z)*V a (y+h) = _
      rw [hf a (Finset.mem_insert_of_mem ha)]
      ring
    have ht := ih (fun a ha => he a (Finset.mem_insert_of_mem ha)) hm h2
    rw [← eliminate_mode hz hf] at ht
    exact hw.mode_zero (fun y => congrFun (sub_eq_zero.mp ht) y) h1

theorem detect_solution (hh : 0 < h) (hd : D.Finite) (hb : Bornology.IsBounded P)
    (hp : 0 < volume P) (hs : OnGrid (support w) D h)
    (he : Constant (lit P) w z) (hw : Negligible h w) : w = 0 := by
  obtain ⟨R,hR⟩ := lit_kernel hb hp
  obtain ⟨E,hE,hd'⟩ := decompose hR hd hh.ne'
  obtain ⟨V,hV,rfl⟩ := hd' _ hw.1 hs _ he
  exact finite_detection hE (fun a _ => (hV a).1) hw

end PlanarTiling.Frequency
