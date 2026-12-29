import PlanarTiling.ProjectionFLC

/-! A periodic locally finite set on a line has bounded mass.
The count in an arbitrary arc is obtained by exact finite summation. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}

open scoped Pointwise
open LinearWindow LineMass
variable {C U : Set ℝ} {t a l : ℝ} {e : Change} {v : Plane}

theorem Repeats.flc (h : Repeats C t) (hl : LocFinite C) (ht : 0 < t) : FLC C := by
  refine flc_of_residues ht.ne' ⟨_,baseZ_finite hl t,?_⟩
  intro z hz
  obtain ⟨n,hn,_⟩ := Strip.offset_unique ht z
  refine ⟨_,⟨(h.int z n).mp hz,hn⟩,-n,?_⟩
  simp

theorem tame_light (h : FLC C) : Tame (light C) := by
  classical
  refine ⟨by rw [light_support]; exact h.localfinite,?_⟩
  intro R
  let K := (C - C) ∩ closedBall (0:ℝ) (R+R)
  have hk : K.Finite := h _ isBounded_closedBall
  refine ⟨K.ncard,?_⟩
  intro x s hs
  let t := s.filter (· ∈ C)
  have ht : t.card ≤ K.ncard := by
    rcases t.eq_empty_or_nonempty with hh|⟨y,hy⟩
    · simp [hh]
    have hy' := Finset.mem_filter.mp hy
    have hi : Injective (fun z : ℝ => z-y) := fun _ _ he => sub_left_inj.mp he
    have he : (fun z => z-y) '' (↑t : Set ℝ) ⊆ K := by
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hz
      refine ⟨sub_mem_sub h₂ hy'.2,?_⟩
      rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
      exact (dist_triangle_right z y x).trans (add_le_add (hs _ h₁) (hs _ hy'.1))
    simpa only [ncard_image_of_injective _ hi,ncard_coe_finset] using ncard_le_ncard he hk
  have he : (∑ z ∈ s, |light C z|) = ∑ _z ∈ t, (1:ℝ) := by
    rw [show t = s.filter (· ∈ C) from rfl,Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ C <;> simp [light,hz]
  rw [he,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast ht

theorem Repeats.light_period (h : Repeats C t) : Periodic (light C) t := by
  intro z
  by_cases hz : z ∈ C
  · rw [light_on hz,light_on ((h z).mp hz)]
  rw [light_off hz,light_off (mt (h z).mpr hz)]

theorem Related_ratio (h : Related t a) (ha : a ≠ 0) :
    ∃ q : ℚ, t / a = q := by
  obtain ⟨i,j,hi,_,he⟩ := h
  refine ⟨(j:ℚ)/i,?_⟩
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,
    div_eq_div_iff ha (Int.cast_ne_zero.mpr hi),mul_comm,he]

theorem count_ratio (hm : MeasurableSet U) (hb : Bornology.IsBounded U)
    (hu : 0 < volume U) (hl : LocFinite C) (hn : C.Nonempty) (ht : 0 < t)
    (hp : Repeats C t) (hc : Constant (light U) (light C) a) :
    ∃ q : ℚ, t / volume.real U = q := by
  have hw := tame_light (hp.flc hl ht)
  have hw' : light C ≠ 0 := by
    obtain ⟨z,hz⟩ := hn
    exact fun h => one_ne_zero ((light_on hz).symm.trans (congrFun h z))
  have hpos := constant_positive hb hu hw (light_nonneg C) hw' hc
  exact Related_ratio (period_ratio_real hm hb hw ht hp.light_period hpos.ne' hc)
    (ENNReal.toReal_pos hu.ne' hb.measure_lt_top.ne).ne'

end PlanarTiling.Project
