import PlanarTiling.CommonParameters

/-! A binary function killed locally by a product of arbitrary
real-step differences in distinct directions is locally a constant
plus bounded integer functions of the transverse coordinates. This
proof uses finite boxes of parameters, without differentiating. -/
noncomputable section
namespace PlanarTiling.Ray
open Set Filter Metric MeasureTheory Shift
variable {I : Type*} [Fintype I] {p x y : Plane} {s : Finset I} {u : I → Plane}
    {f : Config} {a R : ℝ}

theorem Good.difference (hx : Good p s u f a x) (hy : Good p s u f a y)
    (hu : ∀ i, ‖u i‖ = 1) (ha : 0 < a) (hb : Binary f) :
    f x - f y = ∑ i ∈ s, label p y (u i) f a (det (u i) (x-p)) := by
  let D := fun i => atomSet (compareAt p y (u i) f) a (det (u i) (x-p))
    (label p y (u i) f a (det (u i) (x-p)))
  have hd (i) : ENNReal.ofReal a / 4 ≤ volume (D i) :=
    frequentValue_mass ha (compareAt_bound hb _ _ _) _
  obtain ⟨z,hz,hz₁,hz₂,ht,ht'⟩ := hx.common hy hd (fun _ _ h => h.1)
  have hq : z ∈ box I a := box_mem.mpr (fun i => (hz i (mem_univ _)).1)
  have he := first_vertices (v := steps u (z-component u p x)) (w := steps u (z-component u p y))
    (x := x) (y := y) (s := s) (f := f) (vertex_match hq hz₁ hz₂)
  unfold test at ht ht'
  rw [ht,ht',sub_self,eq_comm,sub_eq_zero] at he
  refine he.trans (Finset.sum_congr rfl ?_)
  intro i _
  have h₁ := (hz i (mem_univ _)).2
  have hn : u i ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  unfold compareAt at h₁
  rw [sample_eq hn,sample_eq hn] at h₁
  exact h₁

def RidgeSum (p : Plane) (s : Finset I) (u : I → Plane) (f : Config) : Prop :=
  ∃ (r : ℝ) (c : ℤ) (Z : I → ℝ → ℤ), 0 < r ∧
    (∀ i, Measurable (Z i)) ∧ (∀ i t, (Z i t).natAbs ≤ 1) ∧
    ∀ᵐ x ∂volume, x ∈ ball p r → f x = c + ∑ i ∈ s, Z i (det (u i) (x-p))

theorem ridge_sum (hr : 0 < R) (hs : SimpleRays s u) (hu : ∀ i, ‖u i‖ = 1)
    (hm : Measurable f) (hb : Binary f) (h : MixedZero volume p R s u f) :
    RidgeSum p s u f := by
  have hf : (range f).Finite := by
    apply (show ({0,1} : Set ℤ).Finite by simp).subset
    rintro _ ⟨x,rfl⟩
    exact hb x
  obtain ⟨a,r,ha,hr',hg⟩ := good_bases hr hs hu hm hf h
  obtain ⟨y,hy,hy'⟩ :=
    ((frequently_ae_iff.mpr (measure_ball_pos volume p hr').ne').and_eventually hg).exists
  refine ⟨r,f y,fun i => label p y (u i) f a,hr',fun i => label_meas p y (u i) hm a,
    fun _ _ => frequentValue_bound _ _ _,?_⟩
  filter_upwards [hg] with x hx hx'
  rw [← (hx hx').difference (hy' hy) hu ha hb,add_sub_cancel]

end PlanarTiling.Ray
