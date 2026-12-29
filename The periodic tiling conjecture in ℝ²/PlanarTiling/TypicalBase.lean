import PlanarTiling.ParameterBox
import PlanarTiling.FirstVertices

/-! For almost every base point the difference equation holds for
almost every parameter. Subtracting the longitudinal coordinates of
that point makes each first vertex depend only on one transverse
coordinate and one freely chosen parameter. -/
noncomputable section
namespace PlanarTiling.Ray
open Set Function MeasureTheory Filter Topology Metric Shift
variable {I : Type*} [Fintype I]

def steps (u : I → Plane) (a : I → ℝ) (i : I) := a i • u i

def test (s : Finset I) (u : I → Plane) (f : Config) (a : I → ℝ) (x : Plane) : ℤ :=
  act (differences s (steps u a)) f x

omit [Fintype I] in
theorem test_meas (s : Finset I) (u : I → Plane) {f : Config} (hm : Measurable f) :
    Measurable (fun z : (I → ℝ) × Plane => test s u f z.1 z.2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [test,differences,Finset.prod_empty,act_one] using hm.comp measurable_snd
  | insert i s hi ih =>
    let A := fun z : (I → ℝ) × Plane => (z.1,z.2+steps u z.1 i)
    have hA : Measurable A :=
      measurable_fst.prodMk (measurable_snd.add (((measurable_pi_apply i).comp measurable_fst).smul
        measurable_const))
    have hh := ih.sub (ih.comp hA)
    simpa only [test,apply_insert hi,delta_apply,comp_def,A] using hh

def cost (s : Finset I) (u : I → Plane) (a : I → ℝ) := ∑ i ∈ s, ‖steps u a i‖

omit [Fintype I] in
theorem cost_cont (s : Finset I) (u : I → Plane) : Continuous (cost s u) :=
  continuous_finset_sum s fun i _ => ((continuous_apply i).smul continuous_const).norm

variable {s : Finset I} {u : I → Plane} {f : Config} {p : Plane} {R : ℝ}

theorem typical (hm : Measurable f) (h : MixedZero volume p R s u f) :
    ∀ᵐ x ∂volume, ∀ᵐ z ∂volume, x ∈ ball p R →
      cost s u (z-component u p x) < R → test s u f (z-component u p x) x = 0 := by
  let P := fun (a : I → ℝ) (x : Plane) => x ∈ ball p R → cost s u a < R → test s u f a x = 0
  have hm' : MeasurableSet {z : (I → ℝ) × Plane | P z.1 z.2} := by
    simp only [P,imp_iff_not_or]
    exact (isOpen_ball.measurableSet.preimage measurable_snd).compl.union
      ((measurableSet_lt ((cost_cont s u).measurable.comp measurable_fst) measurable_const).compl.union
      ((test_meas s u hm) (measurableSet_singleton _)))
  have hx : ∀ᵐ a ∂volume, ∀ᵐ x ∂volume, P a x := by
    apply Eventually.of_forall
    intro a
    by_cases ha : cost s u a < R
    · filter_upwards [h a ha] with x hx hxr _
      exact hx hxr
    · exact Eventually.of_forall fun _ _ hh => (ha hh).elim
  filter_upwards [(Measure.ae_ae_comm hm').mp hx] with x he
  exact (measurePreserving_sub_right volume (component u p x)).quasiMeasurePreserving.ae he

end PlanarTiling.Ray
