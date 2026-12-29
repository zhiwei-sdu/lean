import PlanarTiling.ProjectionShift

/-! Pass to a common integral multiple of the horizontal period
which preserves each component that extends in both directions. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}
variable {Z : Set ℝ} {t : ℝ} {I : Type*} {d₀ : I → ℝ}

theorem repeat_component (h : Repeats S t) (hf : (Large Ω S).Finite) (hT : T ∈ Large Ω S) :
    ∃ n : ℕ, 0 < n ∧ Repeats T (n*t) := by
  classical
  letI := hf.fintype
  obtain ⟨⟨u,hu,rfl⟩,hl⟩ := hT
  have hv (n : ℕ) : component Ω S (u+n*t) ∈ Large Ω S :=
    ⟨⟨_,(h.nat n _).mp hu,rfl⟩,shifted_long (h.nat n) hl⟩
  let N := Fintype.card ↥(Large Ω S)
  let f := fun n : Fin (N+1) =>
    (⟨component Ω S (u+n.val*t),hv n.val⟩ : ↥(Large Ω S))
  obtain ⟨i,j,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  suffices ∀ m n : ℕ, m < n → component Ω S (u+m*t) = component Ω S (u+n*t) →
      ∃ k : ℕ, 0 < k ∧ Repeats (component Ω S u) (k*t) by
    rcases lt_or_gt_of_ne hn with hij|hji
    · exact this i j hij (congrArg Subtype.val he)
    exact this j i hji (congrArg Subtype.val he.symm)
  intro m n hmn heq
  refine ⟨n-m,by omega,?_⟩
  intro x
  have eq : x + ((n-m : ℕ):ℝ)*t + m*t = x+n*t := by
    rw [Nat.cast_sub hmn.le]
    ring
  rw [← shift_component (h.nat n) u x,← shift_component (h.nat m) u
    (x + ((n-m : ℕ):ℝ)*t),eq,heq]

theorem common_components (h : Repeats S t) (hf : (Large Ω S).Finite) :
    ∃ n : ℕ, 0 < n ∧ ∀ T ∈ Large Ω S, Repeats T (n*t) := by
  classical
  obtain ⟨n,hn,he⟩ := Average.simultaneously hf.toFinset
    (fun T k => Repeats T (k*t))
    (fun T hT => repeat_component h hf (hf.mem_toFinset.mp hT))
    (by
      intro T _ m k hm
      simpa only [Nat.cast_mul,mul_assoc] using Repeats.nat hm k)
  exact ⟨n,hn,fun _ hT => he _ (hf.mem_toFinset.mpr hT)⟩

theorem band_period (h : Repeats S t) (Ω : Region) : Repeats (band Ω S) t := by
  intro x
  constructor
  · rintro ⟨a,ha,he⟩
    exact ⟨a+t,(h _).mp ha,by simpa only [add_sub_add_right_eq_sub] using he⟩
  rintro ⟨a,ha,he⟩
  exact ⟨a+-t,(h.neg _).mp ha,by rw [show x-(a+-t) = x+t-a by abel]; exact he⟩

end PlanarTiling.Project
