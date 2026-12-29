import PlanarTiling.MovingTrace

/-! Finite operators commute with taking the marked trace in the
eventual, exact sense. No continuity of the indicator is used. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}

open scoped Pointwise
variable {D : Set ℝ} {X : Type} {C : X → Region} {u : Ultrafilter X} {l : Filter X}
  {m : X → ↥A → Plane} {f : Plane → K} {g : X → Plane → K}
variable {n : ℕ} {w : Plane → Fin n}
open Shift
variable {k : K} {r s : X → Plane} {P : Pol}

theorem trace_operator (hr : Tendsto r (u : Filter X) (𝓝 0))
    {m : X → ↥(Sites.limit (u : Filter X) C) → Plane}
    (H : Tracks (u : Filter X) (Sites.limit (u : Filter X) C) C m)
    (ha : Admissible Ω) (hc : ∀ n, Covers Ω (C n))
    (h : MarkLimit (u : Filter X) m g f) (p : Plane) (P : Pol) (k : K) :
    ∀ᶠ n in (u : Filter X), act P (lamp (tagSet (C n) (g n) k)) (p-r n) =
      act P (lamp (traceSet (u : Filter X) m r f k)) p := by
  filter_upwards [P.support.eventually_all.mpr
    (fun i _ => trace_step hr H ha hc h (p+i) k)] with n hn
  rw [as_sum,as_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [sub_add_eq_add_sub,hn i hi]

theorem trace_survives {v : X → Plane} (hv : Tendsto v (u : Filter X) (𝓝 p))
    {m : X → ↥(Sites.limit (u : Filter X) C) → Plane}
    (H : Tracks (u : Filter X) (Sites.limit (u : Filter X) C) C m)
    (ha : Admissible Ω) (hc : ∀ n, Covers Ω (C n))
    (h : MarkLimit (u : Filter X) m g f)
    (hne : ∀ n, v n ∈ support (act P (lamp (tagSet (C n) (g n) k)))) :
    act P (lamp (traceSet (u : Filter X) m (fun n => p-v n) f k)) ≠ 0 := by
  have hr : Tendsto (fun n => p-v n) (u : Filter X) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := p)).sub hv
  obtain ⟨n,hn⟩ := (trace_operator hr H ha hc h p P k).exists
  intro he
  rw [sub_sub_cancel,he,Pi.zero_apply] at hn
  exact hne n hn

theorem act_nonempty (h : act P (lamp A) ≠ 0) : A.Nonempty := by
  by_contra hn
  have he : lamp A = 0 := funext fun x => lamp_off (fun hx => hn ⟨x,hx⟩)
  exact h (by rw [he,act_vanish])

theorem zero_of_period (h : Period A p) (hd : delta p ∣ P) : act P (lamp A) = 0 := by
  obtain ⟨Q,rfl⟩ := hd
  rw [mul_comm]
  apply annihilator
  funext x
  rw [delta_apply,Pi.zero_apply,sub_eq_zero]
  by_cases hx : x ∈ A
  · rw [lamp_on hx,lamp_on ((h x).mp hx)]
  rw [lamp_off hx,lamp_off (mt (h x).mpr hx)]

theorem trace_nonempty (h : act P (lamp (traceSet l m r f k)) ≠ 0) :
    ∃ a : ↥A, f a.val = k ∧ ∀ᶠ n in l, error m n a = r n := by
  obtain ⟨z,hz,he⟩ := act_nonempty h
  exact ⟨⟨z,hz⟩,he⟩

end PlanarTiling.Project
