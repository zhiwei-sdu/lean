import PlanarTiling.MarkedCovers

/-! The same colour density and coherence survive pointed limits. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}

open scoped Pointwise
variable {D : Set ℝ} {X : Type} {C : X → Region} {u : Ultrafilter X} {l : Filter X}
  {m : X → ↥A → Plane} {f : Plane → K} {g : X → Plane → K}

theorem MarkLimit.marked {m : X → ↥(Sites.limit (u : Filter X) C) → Plane}
    (h : MarkLimit (u : Filter X) m g f)
    (H : Tracks (u : Filter X) (Sites.limit (u : Filter X) C) C m)
    (ha : Admissible Ω) (hc : ∀ n, Covers Ω (C n)) (hl : LocFinite D)
    (hs : ∀ n, cols (C n) - cols (C n) ⊆ D)
    (hg : ∀ n, Marked Ω (C n) R (g n)) :
    Marked Ω (Sites.limit (u : Filter X) C) R f := by
  refine ⟨h.coherent H hl hs hg,?_⟩
  intro k p
  choose v hv hv' hv'' using fun n => (hg n).2 k p
  obtain ⟨z,hz,he⟩ := compact_limit (isCompact_closedBall p R) u v
    (Eventually.of_forall hv'')
  have he' : z ∈ Sites.limit (u : Filter X) C := ⟨v,Eventually.of_forall hv,he⟩
  obtain ⟨n,hn,hn'⟩ := ((h ⟨z,he'⟩).and (H.unique ha (Eventually.of_forall hc)
    ⟨z,he'⟩ (Eventually.of_forall hv) he)).exists
  exact ⟨z,he',hn.symm.trans (by rw [hn']; exact hv' n),hz⟩

theorem Marked.recenter (h : Marked Ω A R f) (q : Plane) :
    Marked Ω (Project.recenter A q) R (fun x => f (x+q)) := by
  constructor
  · rintro ⟨_,p,hp,rfl⟩ ⟨_,z,hz,rfl⟩ ht
    simp only [Prod.fst_sub] at ht
    simpa only [sub_add_cancel] using
      h.1 ⟨p,hp⟩ ⟨z,hz⟩ (by simpa only [sub_add_cancel] using ht.shift q.1)
  intro k p
  obtain ⟨z,hz,he,hd⟩ := h.2 k (p+q)
  exact ⟨z-q,⟨z,hz,rfl⟩,by simpa only [sub_add_cancel] using he,by
    rw [mem_closedBall,← dist_add_right (z-q) p q,sub_add_cancel]
    exact hd⟩

theorem differences_recenter (hs : cols A - cols A ⊆ D) (q : Plane) :
    cols (recenter A q) - cols (recenter A q) ⊆ D := by
  rw [cols_recenter]
  rintro _ ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
  change a-q.1-(b-q.1) ∈ D
  rw [sub_sub_sub_cancel_right]
  exact hs (sub_mem_sub ha hb)

def markedFamily (Ω : Region) (D : Set ℝ) (R : ℝ) (n : ℕ) : Set Region :=
  {A | Covers Ω A ∧ cols A - cols A ⊆ D ∧ ∃ f : Plane → Fin n, Marked Ω A R f}

theorem marked_closed (ha : Admissible Ω) (hl : LocFinite D) (R : ℝ)
    {n : ℕ} (hn : 0 < n) : ClosedFamily (markedFamily Ω D R n) := by
  letI : NeZero n := ⟨hn.ne'⟩
  refine ⟨fun _ h => FLC.localfinite (hl.mono h.2.1),?_,?_⟩
  · intro X u C h
    have hc : ∀ i, Covers Ω (C i) := fun i => (h i).1
    have hs : ∀ i, cols (C i) - cols (C i) ⊆ D := fun i => (h i).2.1
    choose g hg using fun i => (h i).2.2
    obtain ⟨m,H⟩ := limit_tracks (u := u) ha (Eventually.of_forall hc)
    obtain ⟨f,hf⟩ := mark_limit u m g
    exact ⟨limit_cover ha hc u,limit_differences H hl hs,f,hf.marked H ha hc hl hs hg⟩
  rintro A ⟨hc,hd,f,hf⟩ q _
  exact ⟨hc.recenter q,differences_recenter hd q,_,hf.recenter q⟩

end PlanarTiling.Project
