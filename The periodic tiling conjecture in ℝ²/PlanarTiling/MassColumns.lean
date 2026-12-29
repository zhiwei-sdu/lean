import PlanarTiling.MassSum

/-! Column bounds uniform in the horizontal position. The plane
uses the maximum norm. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
open Project Shift
variable {A Ω : Region} {F H : Weight} {M : Config} {p : Plane} {S : Set ℝ}

def row (F : Weight) (a : ℝ) : ℝ → ℝ := fun y => F (a,y)
def rate (F : Weight) (a : ℝ) : ℝ := density (row F a)

theorem real_lamp (A : Region) (a : ℝ) :
    row (realOf (lamp A)) a = light (levels A a) := by
  funext z
  by_cases hz : (a,z) ∈ A
  · rw [light_on (show z ∈ levels A a from hz)]
    simp only [row,realOf,lamp_on hz,Int.cast_one]
  rw [light_off (show z ∉ levels A a from hz)]
  simp only [row,realOf,lamp_off hz,Int.cast_zero]

theorem support_real (M : Config) : support (realOf M) = support M := by
  ext p
  simp [mem_support,realOf]

theorem tame_cover (ha : Admissible Ω) (hc : Covers Ω A) : Tame (realOf (lamp A)) := by
  classical
  refine ⟨by rw [support_real,lamp_support]; exact hc.locFinite ha,?_⟩
  intro R
  obtain ⟨n,hn⟩ := window_count ha R
  refine ⟨n,?_⟩
  intro x s hs
  let t := s.filter (· ∈ A)
  have h₁ : (↑t : Region) ⊆ A ∩ closedBall x R := by
    intro z hz
    obtain ⟨hz₁,hz₂⟩ := Finset.mem_filter.mp hz
    exact ⟨hz₂,hs _ hz₁⟩
  have h₂ := (ncard_le_ncard h₁ ((hc.locFinite ha) _ isBounded_closedBall)).trans (hn A hc x)
  rw [ncard_coe_finset] at h₂
  have he : (∑ z ∈ s, |realOf (lamp A) z|) = (∑ _z ∈ t, (1:ℝ)) := by
    rw [show t = s.filter (· ∈ A) from rfl,Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ A <;> simp [realOf,lamp,hz]
  rw [he,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast h₂

theorem Bound.row (h : Bound F R C) (a : ℝ) : Bound (LineMass.row F a) R C := by
  classical
  intro x s hs
  have hi : Injective (Prod.mk a : ℝ → Plane) := fun _ _ he => congrArg Prod.snd he
  have h' := h (a,x) (s.image (Prod.mk a)) (by
    intro p hp
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hp
    rw [Prod.dist_eq,max_le_iff]
    exact ⟨by simp only [dist_self]; exact dist_nonneg.trans (hs _ hy),hs _ hy⟩)
  rw [Finset.sum_image hi.injOn] at h'
  exact h'

theorem Tame.row (h : Tame F) (a : ℝ) : Tame (LineMass.row F a) := by
  constructor
  · intro W hw
    have hf := h.1 ({a} ×ˢ W) ((finite_singleton a).isBounded.prod hw)
    apply (hf.image Prod.snd).subset
    intro y hy
    exact ⟨(a,y),⟨hy.1,rfl,hy.2⟩,rfl⟩
  intro R
  obtain ⟨C,hC⟩ := h.2 R
  exact ⟨C,hC.row a⟩

theorem tame_piece (h : Tame (realOf M)) (s : Finset Plane) (v : Plane → Plane) :
    Tame (realOf (Shift.piece M s v)) := by
  induction s using Finset.induction_on with
  | empty => rwa [piece_empty]
  | @insert i s hi ih =>
    rw [piece_insert M v hi]
    convert ih.sub (ih.shift (v i)) using 1
    funext p
    simp only [realOf,delta_apply,Pi.sub_apply,Int.cast_sub]

end PlanarTiling.LineMass
