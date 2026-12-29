import PlanarTiling.LimitMarks

/-! Number of labels bounded by the number of points in a ball.
The radius is uniform over tilings and all unbounded components. -/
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

def LargeNets (Ω : Region) (R : ℝ) : Prop :=
  ∀ A, Covers Ω A → ∀ T ∈ Large Ω (cols A), Net (part A T) R

def MaxMarks (Ω : Region) (D : Set ℝ) (R : ℝ) (n : ℕ) : Prop :=
  LargeNets Ω R ∧ 0 < n ∧ (markedFamily Ω D R n).Nonempty ∧
    ¬ (markedFamily Ω D R (n+1)).Nonempty

theorem common_radius (ha : Admissible Ω) (hm : MeasurableSet Ω) :
    ∃ R : ℝ, 0 < R ∧ LargeNets Ω R ∧ ∀ A, Covers Ω A → Net A R := by
  obtain ⟨a,ha',h₁⟩ := dense_parts ha hm
  obtain ⟨b,_,h₂⟩ := relative_dense ha
  refine ⟨max a b,lt_max_of_lt_left ha',?_,?_⟩
  · intro A hc T hT p
    obtain ⟨x,hx,hd⟩ := h₁ _ hc _ hT p
    exact ⟨x,hx,lt_max_of_lt_left hd⟩
  intro A hc p
  obtain ⟨x,hx,hd⟩ := h₂ _ hc p
  exact ⟨x,hx,lt_max_of_lt_right hd⟩

theorem Marked.bound (h : Marked Ω A R w) (ha : Admissible Ω) (hc : Covers Ω A) :
    n ≤ (A ∩ closedBall 0 R).ncard := by
  choose v hv he hd using fun k => h.2 k 0
  have hi : InjOn v univ := fun i _ j _ e =>
    (he i).symm.trans ((congrArg w e).trans (he j))
  have hl := (hc.locFinite ha) _ (isBounded_closedBall (x := (0:Plane)) (r := R))
  simpa only [ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] using
    ncard_le_ncard_of_injOn (t := A ∩ closedBall 0 R) v (fun i _ => ⟨hv i,hd i⟩) hi hl

theorem max_marks (ha : Admissible Ω) (hm : MeasurableSet Ω) (hc : Covers Ω A)
    (hs : cols A - cols A ⊆ D) :
    ∃ R : ℝ, 0 < R ∧ ∃ n : ℕ, MaxMarks Ω D R n := by
  classical
  obtain ⟨r,hr,hL,hR⟩ := common_radius ha hm
  obtain ⟨N,hN⟩ := window_count ha r
  let P := fun k : ℕ => (markedFamily Ω D r k).Nonempty
  have hb {k} (h : P k) : k ≤ N := by
    obtain ⟨B,hB,_,g,hg⟩ := h
    exact (hg.bound ha hB).trans (hN _ hB 0)
  have h₁ : P 1 := by
    refine ⟨A,hc,hs,fun _ => 0,fun _ _ _ => rfl,?_⟩
    intro k p
    obtain ⟨a,h₁,h₂⟩ := hR A hc p
    exact ⟨a,h₁,Subsingleton.elim _ _,mem_closedBall.mpr (by rw [dist_comm]; exact h₂.le)⟩
  let n := Nat.findGreatest P N
  exact ⟨r,hr,n,hL,Nat.le_findGreatest (hb h₁) h₁,Nat.findGreatest_spec (hb h₁) h₁,
    fun h => Nat.not_succ_le_self n (Nat.le_findGreatest (hb h) h)⟩

end PlanarTiling.Project
