import PlanarTiling.MaximalMarks

/-! Separating one component creates a new label, keeping a second
large component in the original label. -/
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

def Separate (Ω A : Region) (f : Plane → K) : Prop :=
  ∀ a b : ↥A, f a.val = f b.val → ¬ Isolated Ω (cols A) a.val.1 →
    ¬ Isolated Ω (cols A) b.val.1 → b.val.1 ∈ component Ω (cols A) a.val.1

open Classical in
def separateMark (w : Plane → Fin n) (T : Set ℝ) (a : Plane) : Fin (n+1) :=
  if a.1 ∈ T then Fin.last n else (w a).castSucc

theorem Marked.separateMark (h : Marked Ω A R w) (ha : Admissible Ω)
    (hm : MeasurableSet Ω) (hc : Covers Ω A) (hR : LargeNets Ω R)
    {a b : ↥A} (he : w a.val = w b.val)
    (hT : component Ω (cols A) a.val.1 ∈ Large Ω (cols A))
    (hU : component Ω (cols A) b.val.1 ∈ Large Ω (cols A))
    (hn : b.val.1 ∉ component Ω (cols A) a.val.1) :
    Marked Ω A R (Project.separateMark w (component Ω (cols A) a.val.1)) := by
  classical
  let T := component Ω (cols A) a.val.1
  have h' := large_block hT
  constructor
  · intro p q ht
    have hi : p.val.1 ∈ T ↔ q.val.1 ∈ T :=
      ⟨fun hx => h'.2 _ hx _ (col_mem q) ht,fun hy => h'.2 _ hy _ (col_mem p) ht.symm⟩
    change Project.separateMark w T _ = Project.separateMark w T _
    simp only [Project.separateMark,hi,h.1 p q ht]
  intro k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · intro p
    obtain ⟨q,hq,hd⟩ := hR A hc _ hT p
    exact ⟨q,hq.1,by simp only [Project.separateMark,if_pos hq.2],
      mem_closedBall.mpr (by rw [dist_comm]; exact hd.le)⟩
  intro p
  by_cases hi : i = w a.val
  · obtain ⟨q,hq,hd⟩ := hR A hc _ hU p
    have hx : q.1 ∉ component Ω (cols A) a.val.1 := fun hx => hn (component_back (col_mem b) hq.2 |>
      h'.contains hx)
    have hy : w b.val = w q := h.1.on_component hm ha (a := b) (b := ⟨q,hq.1⟩) hq.2
    exact ⟨q,hq.1,by simp only [Project.separateMark,if_neg hx,hi,he,hy],
      mem_closedBall.mpr (by rw [dist_comm]; exact hd.le)⟩
  obtain ⟨q,hq,hq',hd⟩ := h.2 i p
  have hx : q.1 ∉ component Ω (cols A) a.val.1 := fun hx => hi ((h.1.on_component hm ha
    (a := a) (b := ⟨q,hq⟩) hx).trans hq').symm
  exact ⟨q,hq,by simp only [Project.separateMark,if_neg hx,hq'],hd⟩

theorem MaxMarks.separate (H : MaxMarks Ω D R n) (ha : Admissible Ω)
    (hm : MeasurableSet Ω) (hc : Covers Ω A) (hd : cols A - cols A ⊆ D)
    (h : Marked Ω A R w) : Separate Ω A w := by
  intro a b he ha' hb'
  have hT := (column_cases ha hm hc (col_mem a)).resolve_left ha'
  have hU := (column_cases ha hm hc (col_mem b)).resolve_left hb'
  by_contra hn
  exact H.2.2.2 ⟨A,hc,hd,_,h.separateMark ha hm hc H.1 he hT hU hn⟩

end PlanarTiling.Project
