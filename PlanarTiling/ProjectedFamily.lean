import PlanarTiling.RecurrentColumns
import PlanarTiling.ProjectionTasks

/-! Reduction of the second projection task to recurrent columns. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}

open scoped Pointwise
variable {D : Set ℝ} {X : Type} {C : X → Region} {u : Ultrafilter X} {l : Filter X}
  {m : X → ↥A → Plane} {f : Plane → K} {g : X → Plane → K}

def Recurrent (A : Region) : Prop :=
  LocFinite (cols A) ∧ StableProjection A ∧ ∀ b ∈ cols A, ThickColumn A b

theorem MinCols.recurrent {F : Set Region} (h : MinCols F A) (hf : ClosedFamily F) :
    Recurrent A := ⟨hf.finite A h.1,h.stable hf,fun _ hb => h.thick hf hb⟩

theorem limit_cover (ha : Admissible Ω) (hc : ∀ n, Covers Ω (C n)) (u : Ultrafilter X) :
    Covers Ω (Sites.limit (u : Filter X) C) := by
  obtain ⟨_,H⟩ := limit_tracks (u := u) ha (Eventually.of_forall hc)
  exact H.covers ha (Eventually.of_forall hc)

def restrictedCovers (Ω : Region) (S : Set ℝ) : Set Region :=
  {B | Covers Ω B ∧ cols B ⊆ S}

theorem restricted_closed (ha : Admissible Ω) (hl : LocFinite S) :
    ClosedFamily (restrictedCovers Ω S) := by
  refine ⟨fun _ h => hl.mono h.2,?_,?_⟩
  · intro X u C h
    exact ⟨limit_cover ha (fun n => (h n).1) u,
      cols_limit_subset hl (Eventually.of_forall fun n => (h n).2)⟩
  intro B h q he
  exact ⟨h.1.recenter q,he.trans_subset h.2⟩

theorem recurrent_subprojection (ha : Admissible Ω) (hc : Covers Ω A)
    (hl : LocFinite (cols A)) : ∃ B, Covers Ω B ∧ cols B ⊆ cols A ∧ Recurrent B := by
  have hf := restricted_closed ha hl
  obtain ⟨B,hB,hs⟩ := hf.minimal (A := A) ⟨hc,Subset.rfl⟩
  exact ⟨B,hB.1.1,hs,hB.recurrent hf⟩

theorem single_of_period (h : ∀ Ω, Admissible Ω → MeasurableSet Ω → NoTwo Ω →
    SomeColumn Ω → ∀ A, Covers Ω A → Recurrent A → ∃ t : ℝ, 0 < t ∧ Repeats (cols A) t) :
    SingleProjectionTask := by
  rintro Ω ha hm hn ⟨A,hc,hl,hi⟩
  obtain ⟨B,hB,_,hR⟩ := recurrent_subprojection ha hc hl
  obtain ⟨t,ht,hp⟩ := h Ω ha hm hn ⟨A,hc,hi⟩ B hB hR
  exact ⟨B,t,hB,hR.1,hR.2.1,ht,hp⟩

end PlanarTiling.Project
