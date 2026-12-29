import PlanarTiling.EssentialPeriods

/-! Only level sets have to be measurable. Intersect countably
many full-measure sets after the essential periods are extended. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
open Project Shift
variable {A Ω : Region} {F H : Weight} {M : Config} {p : Plane} {S : Set ℝ}
variable {s : Finset Plane} {d : Plane → Plane} {g : ℝ → ℝ} {J : Finset ℝ}
variable {u : ℝ → ℝ → ℝ} {U : Set ℝ}

theorem countable_constant (hc : (range g).Countable)
    (hm : ∀ c, MeasurableSet {x | g x = c}) (hd : Dense (aePeriods g : Set ℝ)) :
    ∃ c, ∀ᵐ x ∂volume, g x = c := by
  classical
  letI := hc.to_subtype
  let F := fun i : ↥(range g) => fun x => if g x = i.val then (1:ℤ) else 0
  have he (i) : ∃ k : ℤ, ∀ᵐ x ∂volume, F i x = k := by
    have hm' : Measurable (F i) := Measurable.ite (hm _) measurable_const measurable_const
    have hf : (range (F i)).Finite := by
      apply ((finite_singleton (0:ℤ)).insert 1).subset
      rintro _ ⟨x,rfl⟩
      simp only [F]
      split <;> simp
    have hi (t) (ht : t ∈ aePeriods g) : ∀ᵐ x ∂volume, F i x = F i (x+t) := by
      change ∀ᵐ x ∂volume, g x = g (x+t) at ht
      filter_upwards [ht] with x hx
      simp only [F,hx]
    obtain ⟨k,hk⟩ := Shift.constant_of_invariance (measurePreserving_sub_right volume) hm'
      MeasurableSet.univ ((measure_ball_pos volume (0:ℝ) one_pos).trans_le
        (measure_mono (subset_univ _)))
      (fun t => (binary_dense hd hm' hf hi t).mono fun _ hx _ _ => hx)
    exact ⟨k,hk.mono fun _ hx => hx (mem_univ _)⟩
  choose k hk using he
  obtain ⟨y,hy⟩ := (ae_all_iff.mpr hk).exists
  let i : ↥(range g) := ⟨g y,mem_range_self y⟩
  refine ⟨g y,?_⟩
  filter_upwards [hk i] with x hx
  have hh := hx.trans (hy i).symm
  simpa only [i,F,if_true,ite_eq_left_iff,zero_ne_one,imp_false,not_not] using hh

theorem two_period_constant (hc : (range g).Countable)
    (hm : ∀ c, MeasurableSet {x | g x = c})
    (ha : a ≠ 0) (hb : b ≠ 0) (hn : ¬ Related a b)
    (hp : Periodic g a) (he : ∀ᵐ x ∂volume, g x = g (x+b)) :
    ∃ c, ∀ᵐ x ∂volume, g x = c := by
  have h : a ∈ aePeriods g := by
    change ∀ᵐ x ∂volume, g x = g (x+a)
    exact Eventually.of_forall fun x => (hp x).symm
  exact countable_constant hc hm (dense_periods _ ha hb hn h he)

end PlanarTiling.LineMass
