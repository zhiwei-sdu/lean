import PlanarTiling.PositiveRates

/-! On a finite list of nearby columns the sum of the unit samples
is bounded by the mass in a single planar window. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
open Project Shift
variable {A Ω : Region} {F H : Weight} {M : Config} {p : Plane} {S : Set ℝ}

theorem sum_units_le (h : Tame F) (hC : Bound F (max R 1) C) (x : ℝ) (s : Finset ℝ)
    (hs : ∀ a ∈ s, dist a x ≤ R) (n : ℤ) :
    ∑ a ∈ s, units (row F a) n ≤ C := by
  classical
  let W := fun a => (finite_charge (h.row a).1 n (n+1)).toFinset
  let B := fun a => (W a).image (Prod.mk a)
  have hd : (↑s : Set ℝ).PairwiseDisjoint B := by
    intro a _ b _ hn
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨_,_,he⟩ := Finset.mem_image.mp hq
    exact hn (congrArg Prod.fst he.symm)
  have hb : ∀ p ∈ s.biUnion B, dist p (x,(n:ℝ)) ≤ max R 1 := by
    intro p hp
    obtain ⟨a,ha,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    have hx := (finite_charge (h.row a).1 n (n+1)).mem_toFinset.mp hz
    have hy := span_dist (a := n) (b := n+1) (z := z) (right_ne_zero_of_mul hx)
    rw [add_sub_cancel_left,abs_one] at hy
    rw [Prod.dist_eq]
    exact max_le_max (hs a ha) hy
  have he := hC _ _ hb
  rw [Finset.sum_biUnion hd] at he
  apply le_trans _ he
  apply Finset.sum_le_sum
  intro a _
  have hi : Injective (Prod.mk a : ℝ → Plane) := fun _ _ he => congrArg Prod.snd he
  rw [units,charge,finsum_eq_sum_of_support_subset _
    (finite_charge (h.row a).1 n (n+1)).coe_toFinset.ge]
  dsimp only [B]
  rw [Finset.sum_image hi.injOn]
  refine Finset.sum_le_sum fun z _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (span_norm _ _ _)

theorem rate_nonneg (ha : Admissible Ω) (hc : Covers Ω A) (hr : Recurrent A) (x : ℝ) :
    0 ≤ rate (realOf (lamp A)) x := by
  by_cases hx : x ∈ Project.cols A
  · exact (positive_rate ha hc (hr.2.2 x hx)).le
  rw [← rate_support ha hc hr] at hx
  exact (notMem_support.mp hx).ge

theorem tame_rate (ha : Admissible Ω) (hc : Covers Ω A) (hr : Recurrent A) :
    Tame (rate (realOf (lamp A))) := by
  have h := tame_cover ha hc
  refine ⟨by rw [rate_support ha hc hr]; exact hr.1,?_⟩
  intro R
  obtain ⟨C,hC⟩ := h.2 (max R 1)
  refine ⟨C,?_⟩
  intro x s hs
  simp only [abs_of_nonneg (rate_nonneg ha hc hr _)]
  let u := fun a => units (row (realOf (lamp A)) a)
  have hb : ∀ a ∈ s, Bdd (u a) := fun a _ => (h.row a).units
  have he := mean_mono (Bdd.sum s hb) (Bdd.const C) (sum_units_le h hC x s hs)
  rw [mean_sum s hb,mean_const] at he
  exact he

end PlanarTiling.LineMass
