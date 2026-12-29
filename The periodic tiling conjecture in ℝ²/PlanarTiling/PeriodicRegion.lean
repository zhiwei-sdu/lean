import PlanarTiling.StripPeriods

/-! Lemma 12.1 in the horizontal and vertical coordinates of the
paper. The new centre set is countable and the equality is almost
everywhere with respect to planar Lebesgue measure. -/
noncomputable section
namespace PlanarTiling
open Set MeasureTheory Function Shift

theorem lemma121 {Ω A : Region} {U : Set ℝ} {T : ℝ}
    (ha : Admissible Ω) (hd : DenseSites A) (hl : FLC A) (ht : 0 < T)
    (hr : finiteAbscissae A T) (hu : ∀ x, x ∈ U ↔ x+T ∈ U)
    (he : ∀ᵐ x ∂volume, conv (lamp Ω) (lamp A) x = lamp (strip U) x) :
    ∃ A' : Region, A'.Countable ∧ LocFinite A' ∧
      (∀ᵐ x ∂volume, conv (lamp Ω) (lamp A') x = lamp (strip U) x) ∧
      ∃ t : ℝ, 0 < t ∧ Period A' (0,t) ∧
      ∃ n : ℕ, 0 < n ∧ 0 < (n:ℝ)*T ∧ ∃ s : ℝ, Period A' ((n:ℝ)*T,s) := by
  have hn : ∃ u ∈ stripGroup T, u ≠ 0 := ⟨(0,1),strip_vertical _,by simp⟩
  obtain ⟨g,hb,hg,hs,hp⟩ :=
    periodic_target ha (lamp_binary A) (by rwa [lamp_support]) (by rwa [lamp_support])
      (by rw [lamp_support]; exact strip_residues hr)
      (lamp_binary _) (strip_target hu) he hn
  obtain ⟨t,ht',hv,n,hn',s,hw⟩ := strip_periods hp
  refine ⟨support g,hg.countable,hg,?_,t,ht',hv.period,n,hn',by positivity,s,hw.period⟩
  rw [hb.lamp_eq]
  exact hs

end PlanarTiling
