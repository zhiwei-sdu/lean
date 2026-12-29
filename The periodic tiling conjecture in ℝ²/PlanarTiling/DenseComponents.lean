import PlanarTiling.TwoComponents

/-! Uniform relative density of the centres in any component
unbounded in both directions. A single radius works for all
complements and will be used when maximizing colour counts. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}

theorem column_near (ha : Admissible Ω) (hm : MeasurableSet Ω)
    {L : ℝ} (hL : Ω ⊆ ball 0 L) (hc : Covers Ω A)
    (h : Block Ω (cols A) S) (hb : b ∈ S) (y : ℝ) :
    ∃ a ∈ part A S, dist (b,y) a < L+1+L := by
  have ht := Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) (typical_ae hm hc)
  have hp : volume ((fun t : ℝ => t-b) ⁻¹' foot Ω) ≠ 0 := by
    rw [(measurePreserving_sub_right volume b).measure_preimage (foot_meas hm).nullMeasurableSet]
    exact (foot_pos hm ha).ne'
  obtain ⟨s,hs,he⟩ := ((frequently_ae_iff.mpr hp).and_eventually ht).exists
  obtain ⟨t,ht',hg⟩ := ((frequently_ae_iff.mpr
    (measure_ball_pos volume y one_pos).ne').and_eventually he).exists
  obtain ⟨a,⟨ha',hx⟩,_⟩ := hg.2.2
  refine ⟨a,⟨ha',(hg.band_iff h ha' hx).mp ⟨b,hb,hs⟩⟩,?_⟩
  have h₁ : dist (s,t) a < L := by
    rw [dist_eq_norm]
    simpa only [mem_ball,dist_zero_right] using hL hx
  have h₂ : dist b s < L := by
    obtain ⟨z,hz,heq⟩ := foot_subset Ω hs
    have hh := hL hz
    rw [mem_ball,Prod.dist_eq,max_lt_iff,heq] at hh
    simpa only [Prod.fst_zero,dist_zero_right,← dist_eq_norm,dist_comm s b] using hh.1
  have h₃ : dist (b,y) (s,t) < L+1 := by
    rw [Prod.dist_eq,max_lt_iff]
    have h₄ := dist_nonneg (x := b) (y := s)
    rw [dist_comm] at ht'
    change dist b s < _ ∧ dist y t < _
    constructor <;> linarith
  exact (dist_triangle _ (s,t) _).trans_lt (add_lt_add h₃ h₁)

theorem dense_parts (ha : Admissible Ω) (hm : MeasurableSet Ω) :
    ∃ R : ℝ, 0 < R ∧ ∀ A, Covers Ω A → ∀ T ∈ Large Ω (cols A), Net (part A T) R := by
  obtain ⟨r,hr,he⟩ := edge_bound ha
  obtain ⟨L,hL,hb⟩ := ha.1.subset_ball_lt 0 0
  refine ⟨r+(L+1+L),by positivity,?_⟩
  intro A hc T hT p
  obtain ⟨b,hb',hd⟩ := dense_long he hT p.1
  obtain ⟨a,ha',hg⟩ := column_near ha hm hb hc (large_block hT) hb' p.2
  have h₁ : dist p (b,p.2) < r := by
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨hd,by simpa using hr⟩
  exact ⟨a,ha',(dist_triangle _ (b,p.2) _).trans_lt (add_lt_add h₁ hg)⟩

end PlanarTiling.Project
