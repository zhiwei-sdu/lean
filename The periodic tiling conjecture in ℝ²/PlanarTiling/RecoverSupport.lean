import PlanarTiling.MeanDetection
import PlanarTiling.RecoverGrid
import PlanarTiling.RationalPeriods

/-! Lemma 10.3 in the point-weight model. The support of a positive
translation-bounded row with locally finite support is recovered from
finite local complexity of one repeated difference. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory LineMass Average Metric
open scoped Pointwise
variable {a b h x : ℝ} {P D : Set ℝ} {u v : ℝ → ℝ} {n : ℕ}

theorem ratio_related (hb : 0 < b) (hh : 0 < h) (hp : volume.real P ≠ 0)
    (hr : ∃ q : ℚ, b / volume.real P = (q:ℝ))
    (hi : ∃ m : ℕ, volume.real P / h = (m:ℝ)) : Related b h := by
  obtain ⟨q,hq⟩ := hr
  obtain ⟨m,hm⟩ := hi
  apply rational_multiple (q := q * m) hb.ne'
  rw [Rat.cast_mul,Rat.cast_natCast,mul_assoc,← (div_eq_iff hh.ne').mp hm]
  exact (div_eq_iff hp).mp hq

theorem zero_covered (hz : lift v = 0) (b : ℝ) : Covered v b := by
  refine ⟨∅,finite_empty,?_⟩
  rw [← lift_support,hz,support_zero]
  exact fun _ hx => hx.elim

theorem diff_covered (hm : NullMeasurableSet P volume) (hs : Bornology.IsBounded P)
    (hp : 0 < volume P) (hu : Tame u) (hn : ∀ x, 0 ≤ u x)
    (he : LinearWindow.Constant (Project.light P) u 1)
    (hb : 0 < b) (hr : ∃ q : ℚ, b / volume.real P = (q:ℝ))
    (hk : 0 < n) (hf : FLC (support (diff b n u))) : Covered (diff b n u) b := by
  let w := lift (diff b n u)
  by_cases hw : w = 0
  · exact zero_covered hw b
  have hc : Controlled w := lift_control (diff_bdd hu.bdd b n)
  obtain ⟨c,he'⟩ := diff_solution hu hs he b n
  obtain ⟨R,hR⟩ := lit_kernel hs hp
  have hf' : FLC (support w) := by unfold w; rwa [lift_support]
  obtain ⟨t,ht,D,hd,hg⟩ := (lemma101 hR).1 w hw hf' hc _ he'
  obtain ⟨d,I,inst,f,hd',_,hgrid,_,hm'⟩ := lemma102_ae hm hs hp ht hd hg hc he'
  let h := t/(d:ℝ)
  have hh : 0 < h := by unfold h; positivity
  have hp' : volume.real P ≠ 0 := (ENNReal.toReal_pos hp.ne' hs.measure_lt_top.ne).ne'
  have rel : Related b h := by
    by_contra hh'
    have ht' := hm'.resolve_left fun hi => hh' (ratio_related hb hh hp' hr hi)
    have ha := diff_zero_mean hu hn hh hb.ne' hh' hk ht'
    exact hw (detect_solution hh (finite_range f) hs hp hgrid he'
      (negligible_diff hu.bdd hn ha b n))
  apply change_grid rel.symm
  exact ⟨range f,finite_range _,by rwa [← lift_support]⟩

theorem lemma103 (hm : NullMeasurableSet P volume) (hs : Bornology.IsBounded P)
    (hp : 0 < volume P) (hu : Tame u) (hn : ∀ x, 0 ≤ u x)
    (he : LinearWindow.Constant (Project.light P) u 1)
    (hb : 0 < b) (hr : ∃ q : ℚ, b / volume.real P = (q:ℝ))
    (hk : 0 < n) (hf : FLC (support (diff b n u))) :
    ∃ D : Set ℝ, D.Finite ∧ OnGrid (support u) D b :=
  recover_grid hb hu (diff_covered hm hs hp hu hn he hb hr hk hf)

end PlanarTiling.Frequency
