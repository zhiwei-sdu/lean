import PlanarTiling.PositiveAtoms

/-! Evaluate the Bochner integral over a locally finite carrier. The
integrand need not be continuous or measurable outside that carrier. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory LineMass Average Metric
open scoped Pointwise
variable {a b h x : ℝ} {P D : Set ℝ} {u v : ℝ → ℝ} {n : ℕ}
variable {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem atomic_integral (hl : LocFinite μ.support) {f : ℝ → E}
    (hf : Bornology.IsBounded (support f)) :
    (∫ y, f y ∂μ) = ∑ᶠ y, atom μ y • f y := by
  classical
  let H := hl _ hf
  let s := H.toFinset
  have hs (y : ℝ) : y ∈ s ↔ y ∈ μ.support ∧ f y ≠ 0 := H.mem_toFinset
  have ha : ∀ᵐ y ∂μ, y ∉ (↑s : Set ℝ) → f y = 0 := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy hy'
    exact by_contra fun hne => hy' ((hs y).mpr ⟨hy,hne⟩)
  have hi : IntegrableOn f (↑s : Set ℝ) μ := by
    rw [← Set.biUnion_of_singleton (↑s : Set ℝ)]
    exact (integrableOn_finset_iUnion (s := s) (t := fun y => {y})).mpr
      (fun y _ => integrableOn_singleton (hx := (finite_singleton y).isBounded.measure_lt_top))
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero ha,integral_finset s f hi]
  symm
  apply finsum_eq_sum_of_support_subset
  intro y hy
  change atom μ y • f y ≠ 0 at hy
  have hz : atom μ y ≠ 0 ∧ f y ≠ 0 := by
    constructor
    · exact fun e => hy (by rw [e,zero_smul])
    exact fun e => hy (by rw [e,smul_zero])
  exact (hs y).mpr ⟨by rw [← atom_support hl]; exact hz.1,hz.2⟩

theorem indicator_integral (hl : LocFinite μ.support) (hb : Bornology.IsBounded P) (x : ℝ) :
    (∫ y, Project.light P (x-y) ∂μ) = LinearWindow.sum (Project.light P) (atom μ) x := by
  have hf : Bornology.IsBounded (support fun y => Project.light P (x-y)) := by
    apply ((finite_singleton x).isBounded.sub hb).subset
    intro y hy
    have ht : x-y ∈ P := by rw [← Project.light_support P]; exact hy
    exact ⟨x,mem_singleton _,x-y,ht,sub_sub_cancel _ _⟩
  rw [atomic_integral hl hf]
  rfl

theorem weighted_integral (hl : LocFinite μ.support) {g : Signal}
    (hb : Bornology.IsBounded (support g)) (p : Signal) (x : ℝ) :
    (∫ y, p y * g (x-y) ∂μ) = sum g (fun y => (atom μ y : ℂ)*p y) x := by
  have hf : Bornology.IsBounded (support fun y => p y * g (x-y)) := by
    apply ((finite_singleton x).isBounded.sub hb).subset
    intro y hy
    exact ⟨x,mem_singleton _,x-y,right_ne_zero_of_mul hy,sub_sub_cancel _ _⟩
  rw [atomic_integral hl hf]
  exact finsum_congr fun y => by rw [Complex.real_smul,mul_assoc]

theorem lemma103_measure (hm : NullMeasurableSet P volume) (hs : Bornology.IsBounded P)
    (hp : 0 < volume P) (hl : LocFinite μ.support)
    (ht : ∃ C : ℝ, ∀ y : ℝ, μ.real (Ico y (y+1)) ≤ C)
    (he : ∀ᵐ x ∂volume, (∫ y, Project.light P (x-y) ∂μ) = 1)
    (hb : 0 < b) (hr : ∃ q : ℚ, b / volume.real P = (q:ℝ))
    (hk : 0 < n) (hf : FLC (support (diff b n (atom μ)))) :
    ∃ D : Set ℝ, D.Finite ∧ OnGrid μ.support D b := by
  have hc : LinearWindow.Constant (Project.light P) (atom μ) 1 :=
    he.mono fun x hx => (indicator_integral hl hs x).symm.trans hx
  rw [← atom_support hl]
  exact lemma103 hm hs hp (atom_tame hl ht) (atom_nonneg μ) hc hb hr hk hf

end PlanarTiling.Frequency
