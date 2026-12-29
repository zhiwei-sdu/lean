import PlanarTiling.SparseOrbit

/-! Eventual values on a ray inherit every local mass bound.
Sparse jumps give a finite range for these limiting functions. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
variable {J L : Finset ℝ} {Y : Type*} {g : Y → ℝ → ℝ}

def FinalValues (w : ℝ → ℝ) (a : ℝ) (v : ℝ → ℝ) :=
  ∀ x, ∀ᶠ n : ℕ in atTop, w (ray x a n) = v x

theorem ray_succ (x a : ℝ) (n : ℕ) : ray x a (n+1) = ray x a n + a := by
  simp only [ray,Nat.cast_succ,add_mul,one_mul,add_assoc]

theorem ray_forward (x a : ℝ) (n : ℕ) : ray x a (n+1) = ray (x+a) a n := by
  rw [ray_succ,ray,ray,add_right_comm]

theorem jump_telescope (w : ℝ → ℝ) (x a : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, jump a w (ray x a n) = w x - w (ray x a N) := by
  have h := Finset.sum_range_sub' (fun n => w (ray x a n)) N
  simp only [ray_succ,show ray x a 0 = x by simp [ray]] at h
  exact h

theorem Sparse.settle (h : Sparse (jump a w) a) : ∃ v, FinalValues w a v := by
  have hh (x) : ∃ y, ∀ᶠ n : ℕ in atTop, w (ray x a n) = y := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h.1 x)
    refine ⟨w (ray x a N),eventually_atTop.mpr ⟨N,?_⟩⟩
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [ray_succ]
      exact (sub_eq_zero.mp (hN _ hn)).symm.trans ih
  choose v hv using hh
  exact ⟨v,hv⟩

theorem FinalValues.period (h : FinalValues w a v) : Periodic v a := by
  intro x
  obtain ⟨n,hn,hn'⟩ := ((h (x+a)).and ((tendsto_add_atTop_nat 1).eventually (h x))).exists
  rw [ray_forward] at hn'
  exact hn.symm.trans hn'

theorem FinalValues.bound (h : FinalValues w a v) (hw : Bound w R C) : Bound v R C := by
  intro x s hs
  obtain ⟨n,hn⟩ := (s.eventually_all.mpr (fun z _ => h z)).exists
  have he := hw.shift ((n:ℝ)*a) x s hs
  exact le_trans (Finset.sum_congr rfl (fun z hz => congrArg abs (hn z hz).symm)).le he

theorem FinalValues.integral (h : FinalValues w a v) (hw : IntegralWeights w) :
    IntegralWeights v := by
  intro z
  obtain ⟨n,hn⟩ := (h z).exists
  rw [← hn]
  exact hw _

theorem FinalValues.finite (h : FinalValues w a v) (ha : 0 < a) (hw : Tame w)
    (hs : Sparse (jump a w) a) : (range v).Finite := by
  obtain ⟨D,hD,hd⟩ := hs.2
  apply (((Project.baseZ_finite hw.1 a).image w |>.insert 0).sub hD).subset
  rintro _ ⟨x,rfl⟩
  obtain ⟨k,hk,_⟩ := Strip.offset_unique ha x
  let y := x+k*a
  obtain ⟨N,hN⟩ := (h y).exists
  have he := hd y N
  rw [jump_telescope,hN,show v y = v x from h.period.int_mul k x] at he
  refine ⟨w y,?_,_,he,sub_sub_cancel _ _⟩
  by_cases hz : w y = 0
  · exact Or.inl hz
  exact Or.inr ⟨y,⟨hz,hk⟩,rfl⟩

end PlanarTiling.LineMass
