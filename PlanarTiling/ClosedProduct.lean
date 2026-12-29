import PlanarTiling.BallProduct
import PlanarTiling.IntegerLaw

/-! A product of differences only sees the vertices of its
parallelepiped, even when some of the vertices coincide. -/
noncomputable section
namespace PlanarTiling.Shift
open Set MeasureTheory Filter Topology Metric

variable {G I : Type*} [NormedAddCommGroup G] {v w : I → G} {f : G → ℤ}

theorem cube_congr {s : Finset I} {x y : G}
    (h : ∀ t ⊆ s, f (x+∑ i ∈ t, v i) = f (y+∑ i ∈ t, w i)) :
    act (differences s v) f x = act (differences s w) f y := by
  classical
  induction s using Finset.induction_on generalizing x y with
  | empty => simpa only [differences,Finset.prod_empty,act_one,Finset.sum_empty,add_zero]
      using h ∅ (Finset.Subset.refl _)
  | insert i s hi ih =>
    rw [apply_insert hi,apply_insert hi,delta_apply,delta_apply]
    congr 1
    · exact ih fun t ht => h t (ht.trans (Finset.subset_insert _ _))
    · apply ih
      intro t ht
      have h' := h (insert i t) (Finset.insert_subset_insert i ht)
      rw [Finset.sum_insert (mt (@ht i) hi),Finset.sum_insert (mt (@ht i) hi),
          ← add_assoc,← add_assoc] at h'
      exact h'

variable [MeasurableSpace G] [BorelSpace G] [ProperSpace G] {μ : Measure G}
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {X : Type*} {l : Filter X} [l.NeBot] {p : G} {r : ℝ}

theorem closed_product (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ)
    (hm : Measurable f) {s : Finset I} {b : X → I → G}
    (hb : ∀ i ∈ s, Tendsto (fun n => b n i) l (𝓝 (v i)))
    (he : ∀ᶠ n in l, ZeroBall μ p r (act (differences s (b n)) f)) :
    ZeroBall μ p r (act (differences s v) f) := by
  classical
  let A := fun (w : I → G) (t : ↥s.powerset) => ∑ i ∈ t.val, w i
  have hA (t) : Tendsto (fun n => A (b n) t) l (𝓝 (A v t)) :=
    tendsto_finset_sum _ (fun i hi => hb i (Finset.mem_powerset.mp t.property hi))
  let P := fun q : ↥s.powerset → ℤ => ∃ (w : I → G) (y : G),
    act (differences s w) f y = 0 ∧ ∀ t, f (y+A w t) = q t
  have hz : ∀ᵐ x ∂μ, x ∈ ball p r → P (fun t => f (x+A v t)) := by
    apply integer_law tr hm isOpen_ball.measurableSet isBounded_ball.measure_lt_top.ne
      (b := fun n => A (b n)) hA
    filter_upwards [he] with n hn
    filter_upwards [hn] with x hx hx'
    exact ⟨b n,x,hx hx',fun _ => rfl⟩
  filter_upwards [hz] with x hx hxr
  obtain ⟨w,y,h0,hq⟩ := hx hxr
  exact (cube_congr fun t ht => (hq ⟨t,Finset.mem_powerset.mpr ht⟩).symm).trans h0

end PlanarTiling.Shift
