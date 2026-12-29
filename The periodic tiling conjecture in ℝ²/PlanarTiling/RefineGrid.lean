import PlanarTiling.MovingOffsets
import PlanarTiling.GridSpectrum
import PlanarTiling.RateClasses

/-! Refine finitely many progressions to offsets distinct modulo hℚ. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory
open scoped Pointwise
variable {I : Type} [Fintype I] {K : Type} [Field K]
open Metric
variable {t h R : ℝ} {P D : Set ℝ} {z c : ℂ} {w : Signal} {b : I → ℝ}

def line (u h : ℝ) := range fun n : ℤ => u + (n:ℝ)*h

theorem line_injective (u : ℝ) (hh : h ≠ 0) :
    Injective (fun n : ℤ => u + (n:ℝ)*h) :=
  fun _ _ e => Int.cast_injective (mul_right_cancel₀ hh (add_left_cancel e))

theorem line_local (u : ℝ) (hh : h ≠ 0) : LocFinite (line u h) := by
  apply (grid_local (finite_singleton u) hh).mono
  rintro _ ⟨n,rfl⟩
  exact ⟨u,mem_singleton _,n,rfl⟩

omit [Fintype I] in
theorem Apart.unique (ha : Apart b h) {i j : I} {x : ℝ}
    (hi : x ∈ line (b i) h) (hj : x ∈ line (b j) h) : i = j := by
  obtain ⟨m,rfl⟩ := hi
  obtain ⟨n,he⟩ := hj
  by_contra hn
  apply ha i j hn ((n:ℚ)-m)
  rw [Rat.cast_sub,Rat.cast_intCast,Rat.cast_intCast]
  linarith

theorem refine_grid (ht : 0 < t) (hd : D.Finite) :
    ∃ (d : ℕ) (J : Type) (_ : Fintype J) (u : J → ℝ), 0 < d ∧
      Apart u (t/d) ∧ OnGrid (grid D t) (range u) (t/d) := by
  classical
  letI := hd.fintype
  obtain ⟨d,m,r,hp,he,ha⟩ := Rates.normalize fun y : ↥D => y.val/t
  let J := ↥(range r)
  letI := (finite_range r).fintype
  let u (j : J) := j.val*(t/d)
  have hn : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hn' : t/(d:ℝ) ≠ 0 := div_ne_zero ht.ne' hn
  refine ⟨d,J,inferInstance,u,hp,?_,?_⟩
  · intro i j hij q eq
    change i.val * _ - j.val * _ = _ at eq
    rw [← sub_mul] at eq
    have hne : i.val ≠ j.val := fun e => hij (Subtype.ext e)
    obtain ⟨k,hk⟩ := i.property
    obtain ⟨l,hl⟩ := j.property
    rw [← hk,← hl] at hne eq
    exact ha k l hne q (mul_right_cancel₀ hn' eq)
  rintro x ⟨y,hy,n,rfl⟩
  let i : ↥D := ⟨y,hy⟩
  let j : J := ⟨r i,mem_range_self i⟩
  refine ⟨u j,mem_range_self j,m i+n*(d:ℤ),?_⟩
  have hx : r i + (m i : ℝ) = (d:ℝ) * (y/t) := (he i).symm
  change y + _ = r i * (t/d) + _
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,add_mul,← add_assoc,← add_mul,hx]
  field_simp

end PlanarTiling.Frequency
