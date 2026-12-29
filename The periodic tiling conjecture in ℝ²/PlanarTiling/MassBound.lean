import PlanarTiling.ProjectionPeriod
import PlanarTiling.DirectionMean

/-! Translation-bounded real weights. A bound is tested on arbitrary
finite subsets, so it passes to eventual pointwise limits. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {G : Type} [NormedAddCommGroup G] {w v : G → ℝ} {R C : ℝ}

def Bound (w : G → ℝ) (R C : ℝ) : Prop :=
  ∀ x : G, ∀ s : Finset G, (∀ y ∈ s, dist y x ≤ R) → ∑ y ∈ s, |w y| ≤ C

def Tame (w : G → ℝ) : Prop :=
  LocFinite (support w) ∧ ∀ R : ℝ, ∃ C : ℝ, Bound w R C

theorem Bound.nonneg (h : Bound w R C) : 0 ≤ C := by
  simpa using h 0 ∅ (by simp)

theorem Bound.shift (h : Bound w R C) (p : G) : Bound (fun z => w (z+p)) R C := by
  classical
  intro x s hs
  have hi : Injective (fun z => z+p) := fun _ _ he => add_right_cancel he
  have h' := h (x+p) (s.image (fun z => z+p)) (by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    simpa only [dist_add_right] using hs _ hy)
  rwa [Finset.sum_image hi.injOn] at h'

theorem Bound.sub {D : ℝ} (h : Bound w R C) (k : Bound v R D) :
    Bound (w-v) R (C+D) := by
  intro x s hs
  refine le_trans (Finset.sum_le_sum fun i _ => abs_sub (w i) (v i)) ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (h _ _ hs) (k _ _ hs)

theorem Tame.bdd (h : Tame w) : Bdd w := by
  obtain ⟨C,hC⟩ := h.2 0
  exact ⟨C,fun x => by simpa using hC x {x} (by simp)⟩

theorem Tame.shift (h : Tame w) (p : G) : Tame (fun z => w (z+p)) := by
  constructor
  · apply (h.1.add_finite (finite_singleton (-p))).mono
    intro z hz
    exact ⟨z+p,hz,-p,mem_singleton _,add_neg_cancel_right _ _⟩
  intro R
  obtain ⟨C,hC⟩ := h.2 R
  exact ⟨C,hC.shift p⟩

theorem Tame.sub (h : Tame w) (k : Tame v) : Tame (w-v) := by
  constructor
  · apply (h.1.union k.1).mono
    intro z hz
    by_contra hn
    rw [mem_union,not_or] at hn
    exact hz (by rw [Pi.sub_apply,notMem_support.mp hn.1,notMem_support.mp hn.2,sub_zero])
  intro R
  obtain ⟨C,hC⟩ := h.2 R
  obtain ⟨D,hD⟩ := k.2 R
  exact ⟨_,hC.sub hD⟩

theorem bounded_finsum {u : G → ℝ} (h : Bound w R C) {x : G} {M : ℝ}
    (hl : LocFinite (support w)) (hM : 0 ≤ M)
    (hs : ∀ z, u z ≠ 0 → dist z x ≤ R) (hu : ∀ z, |u z| ≤ M) :
    |∑ᶠ z, w z * u z| ≤ C * M := by
  classical
  let F := hl (closedBall x R) isBounded_closedBall
  have he : support (fun z => w z * u z) ⊆ ↑F.toFinset :=
    fun z hz => F.mem_toFinset.mpr ⟨left_ne_zero_of_mul hz,hs z (right_ne_zero_of_mul hz)⟩
  rw [finsum_eq_sum_of_support_subset _ he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun i => |w i| * M) fun i _ => ?_) ?_
  · exact (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _))
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h x F.toFinset fun i hi => (F.mem_toFinset.mp hi).2) hM

end PlanarTiling.LineMass
