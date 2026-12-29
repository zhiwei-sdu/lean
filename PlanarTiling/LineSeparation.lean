import PlanarTiling.ConstantBall

/-! The one-dimensional form of the local separation lemma. On a
line every surviving factor has the same direction. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Filter Function MeasureTheory Topology Metric Equiv
variable {I X : Type*}

theorem SimpleRays.only_one {s : Finset I} {u : I → ℝ}
    (hs : SimpleRays s u) (hn : s.Nonempty) (hu : ∀ i, ‖u i‖ = 1) :
    ∃ i : I, s = {i} := by
  obtain ⟨i,hi⟩ := hn
  refine ⟨i,Finset.eq_singleton_iff_unique_mem.mpr ⟨hi,?_⟩⟩
  intro j hj
  by_contra hne
  have h0 : u i ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  exact hs j hj i hi hne (u j/u i) (div_mul_cancel₀ _ h0)

variable [Fintype I] [DecidableEq I] {l : Filter X} [l.NeBot] {h : X → I → ℝ}
    {F : I → ℝ → ℤ} {B : ℕ} {p R : ℝ}

theorem separate_line (hR : 0 < R)
    (hm : ∀ i, Measurable (F i)) (hb : ∀ i x, (F i x).natAbs ≤ B)
    (hlim : ∀ i, Tendsto (fun n => h n i) l (𝓝 0))
    (hi : ∀ᶠ n in l, Injective (h n)) (c : X → ℤ)
    (hs : ∀ᶠ n in l, ∀ᵐ x ∂volume, x ∈ ball p R → ∑ i, F i (x+h n i) = c n) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, ConstantOn volume (ball p r) (F i) := by
  obtain ⟨s,u,r,hn,hu,hr,hq,hz⟩ :=
    simple_local (measurePreserving_sub_right volume) hR hm hb hlim hi c hs
  obtain ⟨j,rfl⟩ := hq.only_one hn hu
  refine ⟨r/2,by positivity,?_⟩
  intro i
  apply constant_ball (measurePreserving_sub_right volume) (hm i) hr
  intro v hv
  have h0 : u j ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have eq : (v/u j) • u j = v := div_mul_cancel₀ _ h0
  have ht := hz i (fun _ => v/u j)
    (by simpa only [Finset.sum_singleton,eq] using hv)
  simpa only [differences,Finset.prod_singleton,eq] using ht

end PlanarTiling.Shift
