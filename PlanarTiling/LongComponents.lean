import PlanarTiling.BlockTargets

/-! A component unbounded in both directions meets every interval
of a fixed length. All constants are independent of the complement. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}

def Long (S : Set ℝ) : Prop := (∀ x, ∃ a ∈ S, a < x) ∧ ∀ x, ∃ a ∈ S, x < a

def Large (Ω : Region) (S : Set ℝ) : Set (Set ℝ) :=
  {T | (∃ a ∈ S, T = component Ω S a) ∧ Long T}

theorem large_block (h : T ∈ Large Ω S) : Block Ω S T := by
  obtain ⟨a,_,rfl⟩ := h.1
  exact component_block _ _ _

theorem large_member (h : T ∈ Large Ω S) (hx : x ∈ T) :
    component Ω S x = T := by
  obtain ⟨a,ha,rfl⟩ := h.1
  exact component_eq ha hx

theorem large_disjoint (h : T ∈ Large Ω S) (g : U ∈ Large Ω S) (hne : T ≠ U) :
    Disjoint T U :=
  disjoint_left.mpr fun _ ht hu => hne ((large_member h ht).symm.trans (large_member g hu))

theorem edge_bound (ha : Admissible Ω) :
    ∃ R : ℝ, 0 < R ∧ ∀ a b : ℝ, Touch Ω a b → dist a b < R := by
  obtain ⟨R,hr,hR⟩ := (foot_bounded ha).subset_ball_lt 0 0
  refine ⟨R+R,by positivity,fun a b h => ?_⟩
  obtain ⟨t,hu,hv⟩ := h.exists
  have h₁ : |t-a| < R := by simpa [mem_ball,Real.dist_eq] using hR hu
  have h₂ : |t-b| < R := by simpa [mem_ball,Real.dist_eq] using hR hv
  rw [Real.dist_eq,abs_lt]
  rw [abs_lt] at h₁ h₂
  constructor <;> linarith

theorem dense_long (ht : ∀ a b : ℝ, Touch Ω a b → dist a b < R)
    (h : T ∈ Large Ω S) (x : ℝ) : ∃ a ∈ T, dist x a < R := by
  obtain ⟨a,ha,ha'⟩ := h.2.1 x
  obtain ⟨b,hb,hb'⟩ := h.2.2 x
  by_contra! hn
  have h' : Block Ω S (T ∩ Iio x) := by
    refine ⟨fun _ hy => (large_block h).1 hy.1,?_⟩
    rintro u ⟨hu,hu'⟩ v hv he
    refine ⟨(large_block h).2 _ hu _ hv he,?_⟩
    change u < x at hu'
    change v < x
    by_contra! hy
    have h₀ := hn u hu
    have h₁ := ht u v he
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hu')] at h₀
    rw [Real.dist_eq,abs_lt] at h₁
    linarith
  have h₁ : b ∈ component Ω S a := (large_member h ha).symm ▸ hb
  exact hb'.not_ge (le_of_lt (show b < x from (h'.contains ⟨ha,ha'⟩ h₁).2))

theorem finitely_many_long (ha : Admissible Ω) (hs : LocFinite S) :
    (Large Ω S).Finite := by
  obtain ⟨R,_,hR⟩ := edge_bound ha
  apply ((hs (ball 0 R) isBounded_ball).image (component Ω S)).subset
  intro T hT
  obtain ⟨a,ha',hd⟩ := dense_long hR hT 0
  exact ⟨a,⟨(large_block hT).1 ha',by rwa [mem_ball,dist_comm]⟩,large_member hT ha'⟩

end PlanarTiling.Project
