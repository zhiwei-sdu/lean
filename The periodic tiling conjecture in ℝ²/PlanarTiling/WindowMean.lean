import PlanarTiling.ClippedLength

/-! Averaging a clipped family reproduces the column density
times the measure of its section, also for signed weights. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
open Project Shift
variable {A Ω : Region} {F H : Weight} {M : Config} {p : Plane} {S : Set ℝ}
variable {I : Type*} {U V W : Set ℝ}

def boundary (U : Set ℝ) (w : ℝ → ℝ) (n : ℤ) :=
  ∑ᶠ z, w z * cutError U n z

def unitWindow (n : ℤ) : Set ℝ := Ico n (n+1)

def sample (U : Set ℝ) (w : ℝ → ℝ) (n : ℤ) : ℝ :=
  ∑ᶠ z, w z * volume.real (unitWindow n ∩ pushed U z)

theorem cut_radius (hb : Bornology.IsBounded U) :
    ∃ R : ℝ, 0 ≤ R ∧ U ⊆ closedBall 0 R := by
  obtain ⟨R,hR,h⟩ := hb.subset_ball_lt 0 0
  exact ⟨R,hR.le,h.trans ball_subset_closedBall⟩

theorem cut_finite (hm : MeasurableSet U) (hb : Bornology.IsBounded U) (hw : Tame w)
    (a : ℝ) : (support (fun z => w z * cutError U a z)).Finite := by
  obtain ⟨R,hR,h⟩ := cut_radius hb
  apply (hw.1 (closedBall a R) isBounded_closedBall).subset
  exact fun _ hx => ⟨left_ne_zero_of_mul hx,cut_support hm hR h (right_ne_zero_of_mul hx)⟩

theorem boundary_bdd (hm : MeasurableSet U) (hb : Bornology.IsBounded U) (hw : Tame w) :
    Bdd (boundary U w) := by
  obtain ⟨R,hR,h⟩ := cut_radius hb
  obtain ⟨C,hC⟩ := hw.2 R
  exact ⟨C * volume.real U,fun n => bounded_finsum hC (x := (n:ℝ)) hw.1 ENNReal.toReal_nonneg
    (fun _ hx => cut_support hm hR h hx) (cut_le hm hb _)⟩

theorem sample_eq (hm : MeasurableSet U) (hb : Bornology.IsBounded U) (hw : Tame w)
    (n : ℤ) :
    sample U w n = units w n * volume.real U + (boundary U w (n+1) - boundary U w n) := by
  let a := (n:ℝ)
  let b := a+1
  have h₁ : (support fun z => w z * spanWeight a b z * volume.real U).Finite :=
    (finite_charge hw.1 a b).subset (fun _ hx => left_ne_zero_of_mul hx)
  have h₂ := cut_finite hm hb hw b
  have h₃ := cut_finite hm hb hw a
  have h₄ : (support fun z => w z * cutError U b z - w z * cutError U a z).Finite := by
    apply (h₂.union h₃).subset
    intro z hz
    by_contra hn
    rw [mem_union,not_or] at hn
    exact hz (by dsimp only; rw [notMem_support.mp hn.1,notMem_support.mp hn.2,sub_zero])
  rw [units,charge,finsum_mul,boundary,boundary,Int.cast_add,Int.cast_one,
    ← finsum_sub_distrib h₂ h₃,← finsum_add_distrib h₁ h₄]
  apply finsum_congr
  intro z
  change w z * volume.real (Ico a b ∩ pushed U z) = _
  rw [clip_eq hm hb (show a ≤ b by dsimp [b]; linarith)]
  ring

theorem sample_bdd (hm : MeasurableSet U) (hb : Bornology.IsBounded U) (hw : Tame w) :
    Bdd (sample U w) := by
  have h := boundary_bdd hm hb hw
  rw [funext (sample_eq hm hb hw)]
  exact (scale_bdd hw.units _).add ((h.comp (fun n => n+1)).sub h)

theorem sample_mean (hm : MeasurableSet U) (hb : Bornology.IsBounded U) (hw : Tame w) :
    mean (sample U w) = density w * volume.real U := by
  exact (mean_boundary (scale_bdd hw.units _) (boundary_bdd hm hb hw)
    (sample_eq hm hb hw)).trans (mean_scale hw.units _)

end PlanarTiling.LineMass
