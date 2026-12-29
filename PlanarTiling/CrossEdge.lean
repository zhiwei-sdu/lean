import PlanarTiling.SlidingColors
import PlanarTiling.ShortEdges

/-! A nontrivial colouring of a connected centre graph has a
bichromatic short edge. Sliding its first endpoint gives a segment
of attainable differences within a uniform radius. -/
noncomputable section
namespace PlanarTiling.Sites
open Set Function Metric Filter Topology MeasureTheory
variable {X : Type*} {l : Filter X} {u : Ultrafilter X} {B : X → Region}
    {A Ω : Region} {m : X → ↥A → Plane}

open Ray Relation
variable {K : Type*} {c : ↥A → K} {d : Plane} {R : ℝ}

def Mixed (c : ↥A → K) : Prop := ∃ a b, c a ≠ c b

theorem crossing_edge (h : Net A R) (hr : 0 < R) (hc : Mixed c) :
    ∃ a b : ↥A, c a ≠ c b ∧ dist a.val b.val < 3*R := by
  by_contra! hn
  obtain ⟨a,b,hne⟩ := hc
  apply hne
  have he {x y : Plane} (hx : x ∈ A) (hy : y ∈ A) (ht : Near A (3*R) x y) :
      c ⟨x,hx⟩ = c ⟨y,hy⟩ := by
    by_contra h'
    exact (hn ⟨x,hx⟩ ⟨y,hy⟩ h').not_gt ht.2.2.2
  have path {z : Plane} (hz : ReflTransGen (Near A (3*R)) a.val z) :
      ∀ h' : z ∈ A, c a = c ⟨z,h'⟩ := by
    induction hz with
    | refl => exact fun _ => rfl
    | tail _ step ih =>
      exact fun h' => (ih step.1).trans (he step.1 h' step)
  exact path (h.connected hr a.property b.property) b.property

theorem ParallelPaint.slide_difference [Countable K] (H : ParallelPaint Ω c d)
    (hc : Covers Ω A) {a b : ↥A} (hne : c a ≠ c b) {z : Plane} (hz : det d z = 0) :
    a.val - b.val + z ∈ attainable Ω := by
  classical
  letI := hc.1.to_subtype
  let w := fun k => if k = c a then z else 0
  have hw (k) : det d (w k) = 0 := by
    unfold w
    split
    · exact hz
    simp [det]
  let y := fun p : ↥A => p.val + w (c p)
  have hy : Covers Ω (range y) := (H.slide hc w hw).covers
  have hp := difference_mem hy (mem_range_self a) (mem_range_self b)
  simpa only [y,w,if_true,if_neg hne.symm,add_zero,add_sub_right_comm] using hp

def Splits (Ω : Region) (d : Plane) : Prop :=
  d ≠ 0 ∧ ∃ A, Covers Ω A ∧ ∃ c : ↥A → Bool, Mixed c ∧ ParallelPaint Ω c d

theorem split_of_mixed (hc : Covers Ω A) (hd : d ≠ 0)
    (H : ParallelPaint Ω c d) (hm : Mixed c) : Splits Ω d := by
  classical
  obtain ⟨a,b,hne⟩ := hm
  let f := fun k => decide (k = c a)
  exact ⟨hd,A,hc,f ∘ c,⟨a,b,by simp [f,hne.symm]⟩,H.recolor f⟩

end PlanarTiling.Sites
