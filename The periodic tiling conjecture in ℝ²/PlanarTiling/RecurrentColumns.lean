import PlanarTiling.MinimalColumns

/-! Every column of an inclusion-minimal projection is vertically
relatively dense. The gap bound may depend on the column. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}
variable {Z : Set ℝ} {t : ℝ} {I : Type*} {d₀ : I → ℝ}


def ThickColumn (A : Region) (b : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ y, ∃ z ∈ levels A b, dist y z < r

theorem vertical_preserves (A : Region) (y : ℝ) :
    cols (recenter A (0,y)) = cols A :=
  recenter_cols_eq (by intro x; simp)

theorem MinCols.thick {F : Set Region} (h : MinCols F A) (hf : ClosedFamily F)
    (hb : b ∈ cols A) : ThickColumn A b := by
  classical
  by_contra! hn
  unfold ThickColumn at hn
  push Not at hn
  choose y hy using fun n : ℕ => hn ((n:ℝ)+1) (by positivity)
  let C : ℕ → Region := fun n => recenter A (0,y n)
  have hc (n) : cols (C n) = cols A := vertical_preserves _ _
  have he : cols (Sites.limit (tailU : Filter ℕ) C) = cols A :=
    h.limit_eq hf tailU (fun n => (0,y n)) hc
  obtain ⟨p,⟨f,hf',hp⟩,rfl⟩ := he.symm.subset hb
  have hx : ∀ᶠ n in (tailU : Filter ℕ), (f n).1 ∈ cols A := by
    filter_upwards [hf'] with n hn
    rw [← hc n]
    exact ⟨_,hn,rfl⟩
  have hfix := eventually_fixed (hf.finite _ h.1) ((continuous_fst.tendsto p).comp hp) hx
  obtain ⟨m,hm⟩ := exists_nat_gt |p.2|
  obtain ⟨n,⟨⟨hn,he'⟩,hd⟩,hmn⟩ :=
    (((hf'.and hfix).and (((continuous_snd.tendsto p).comp hp).eventually
      (ball_mem_nhds p.2 one_pos))).and ((eventually_ge_atTop m).filter_mono tailU_le)).exists
  obtain ⟨a,ha,heq⟩ := hn
  change dist (f n).2 p.2 < 1 at hd
  change (f n).1 = p.1 at he'
  rw [← heq,Prod.fst_sub,sub_zero] at he'
  have hz : a.2 ∈ levels A p.1 := by
    rw [← he']
    exact ha
  have hu := hy n a.2 hz
  rw [← heq,Prod.snd_sub] at hd
  have hm' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  rw [dist_comm,Real.dist_eq] at hu
  have hv := dist_triangle (a.2 - y n) p.2 0
  rw [dist_zero_right,dist_zero_right,Real.norm_eq_abs,Real.norm_eq_abs] at hv
  linarith

end PlanarTiling.Project
