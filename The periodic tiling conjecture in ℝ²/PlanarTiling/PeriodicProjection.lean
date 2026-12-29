import PlanarTiling.RationalPeriods

/-! The recurrent projection is periodic in either branch.
The retraction argument needs the common nonzero height only
on the positive footprint and only almost everywhere. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
open Project Shift
variable {A Ω : Region} {F H : Weight} {M : Config} {p : Plane} {S : Set ℝ}
variable {s : Finset Plane} {d : Plane → Plane} {g : ℝ → ℝ} {J : Finset ℝ}
variable {u : ℝ → ℝ → ℝ} {U : Set ℝ}
open LinearWindow

theorem indicator_equation (hw : Tame w) (h : UniformHeight Ω a)
    (he : Constant (lengthAt Ω) w 1) : Constant (light (foot Ω)) w (1/a) := by
  letI := hw.1.countable.to_subtype
  have hh : ∀ᵐ x ∂volume, ∀ z : ↥(support w),
      lengthAt Ω (x-z.val) = light (foot Ω) (x-z.val) * a := by
    apply ae_all_iff.mpr
    intro z
    filter_upwards [(measurePreserving_sub_right volume z.val).quasiMeasurePreserving.ae h.2]
      with x hx
    by_cases hz : x-z.val ∈ foot Ω
    · rw [hx hz,light_on hz,one_mul]
    rw [length_off hz,light_off hz,zero_mul]
  filter_upwards [hh,he] with x hx hx'
  rw [eq_div_iff h.1.ne',← hx',LinearWindow.sum,LinearWindow.sum,finsum_mul]
  apply finsum_congr
  intro z
  by_cases hz : w z = 0
  · simp only [hz,zero_mul]
  rw [mul_assoc,hx ⟨z,hz⟩]

theorem support_period (hp : Periodic w t) : Repeats (support w) t := by
  intro x
  simp only [mem_support,hp x]

theorem projection_period : ProjectionPeriod := by
  intro Ω A ha hm hc hr hp hchoice
  obtain ⟨J,u,hJ,hu⟩ := projection_expansion ha hm hc hr hp
  have hn := rate_nonneg ha hc hr
  have he := rate_support ha hc hr
  suffices ∃ t, 0 < t ∧ Periodic (rate (realOf (lamp A))) t by
    obtain ⟨t,ht,hp'⟩ := this
    exact ⟨t,ht,he ▸ support_period hp'⟩
  rcases hchoice with hf|⟨a,ha'⟩
  · exact hu.period_of_flc hJ hn (by rwa [he])
  have hw := tame_rate ha hc hr
  exact hu.period_of_indicator hJ hw (foot_meas hm) (foot_bounded ha)
    (foot_pos hm ha) hn (indicator_equation hw ha' (rate_equation ha hm hc hr))

end PlanarTiling.LineMass
