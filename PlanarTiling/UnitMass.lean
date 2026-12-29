import PlanarTiling.RecoverSupport

/-! A single uniform unit-interval bound suffices for all the translated
window bounds used in the one-dimensional arguments. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory LineMass Average Metric
open scoped Pointwise
variable {a b h x : ℝ} {P D : Set ℝ} {u v : ℝ → ℝ} {n : ℕ}

def UnitMass {V : Type} [Norm V] (w : ℝ → V) :=
  ∃ C : ℝ, ∀ x : ℝ, ∀ s : Finset ℝ, (∀ y ∈ s, y ∈ Ico x (x+1)) → ∑ y ∈ s, ‖w y‖ ≤ C

theorem UnitMass.control {w : Signal} (hw : UnitMass w) : Controlled w := by
  obtain ⟨C,hC⟩ := hw
  exact ⟨C,fun x => by simpa using hC x {x} (by simp)⟩

theorem interval_bound {C : ℝ}
    (hc : ∀ x : ℝ, ∀ s : Finset ℝ, (∀ y ∈ s, y ∈ Ico x (x+1)) → ∑ y ∈ s, ‖u y‖ ≤ C)
    (n : ℕ) (x : ℝ) (s : Finset ℝ) (hs : ∀ y ∈ s, y ∈ Ico x (x+n)) :
    ∑ y ∈ s, ‖u y‖ ≤ (n:ℝ) * C := by
  induction n generalizing s with
  | zero =>
    have he : s = ∅ := Finset.eq_empty_of_forall_notMem fun a ha => by
      simpa using hs a ha
    simp [he]
  | succ n ih =>
    rw [← Finset.sum_filter_add_sum_filter_not s (fun y => y < x+n),
      Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine add_le_add (ih _ ?_) (hc (x+n) _ ?_)
    · intro y hy
      obtain ⟨hy,hlt⟩ := Finset.mem_filter.mp hy
      exact ⟨(hs _ hy).1,hlt⟩
    intro y hy
    obtain ⟨hy,hge⟩ := Finset.mem_filter.mp hy
    have hlt := (hs _ hy).2
    rw [Nat.cast_add,Nat.cast_one,← add_assoc] at hlt
    exact ⟨le_of_not_gt hge,hlt⟩

theorem UnitMass.tame (hw : UnitMass u) (hl : LocFinite (support u)) : Tame u := by
  obtain ⟨C,hC⟩ := hw
  refine ⟨hl,fun R => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (R+R)
  refine ⟨(n:ℝ)*C,fun x s hs => ?_⟩
  simp only [← Real.norm_eq_abs]
  apply interval_bound hC n (x-R)
  intro y hy
  have ht := hs y hy
  rw [Real.dist_eq,abs_le] at ht
  constructor <;> linarith

end PlanarTiling.Frequency
