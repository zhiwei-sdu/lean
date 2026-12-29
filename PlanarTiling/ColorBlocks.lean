import PlanarTiling.ProjectionGraph

/-! A connected component has a single colour. Conversely every
union of components gives a freely sliding class. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}

def regionOf (c : ↥A → K) (k : K) : Set ℝ := {x | ∃ a : ↥A, c a = k ∧ a.val.1 = x}

theorem Coherent.block (h : Coherent Ω c) (k : K) :
    Block Ω (cols A) (regionOf c k) := by
  constructor
  · rintro _ ⟨a,_,rfl⟩
    exact ⟨a.val,a.property,rfl⟩
  rintro _ ⟨a,rfl,rfl⟩ _ ⟨b,hb,rfl⟩ ht
  exact ⟨⟨b,hb⟩,(h a ⟨b,hb⟩ ht).symm,rfl⟩

theorem col_mem (a : ↥A) : a.val.1 ∈ cols A := ⟨a.val,a.property,rfl⟩

theorem Coherent.on_component (h : Coherent Ω c) (hm : MeasurableSet Ω)
    (ha : Admissible Ω) {a b : ↥A}
    (he : b.val.1 ∈ component Ω (cols A) a.val.1) : c a = c b := by
  obtain ⟨g,hg,hg'⟩ := (h.block (c a)).contains (x := a.val.1) ⟨a,rfl,rfl⟩ he
  exact hg.symm.trans (h _ _ (hg'.symm ▸ touch_refl hm ha b.val.1))

open Classical in
def mark (A : Region) (T : Set ℝ) (a : ↥A) := decide (a.val.1 ∈ T)

theorem mark_iff {a : ↥A} : mark A T a = true ↔ a.val.1 ∈ T := by
  classical
  simp [mark]

theorem Block.tags (h : Block Ω (cols A) T) : Coherent Ω (mark A T) := by
  intro a b ht
  have he : a.val.1 ∈ T ↔ b.val.1 ∈ T :=
    ⟨fun hx => h.2 _ hx _ (col_mem b) ht,fun hy => h.2 _ hy _ (col_mem a) ht.symm⟩
  exact Bool.eq_iff_iff.mpr (mark_iff.trans (he.trans mark_iff.symm))

theorem Block.slide (h : Block Ω (cols A) T) (hm : MeasurableSet Ω)
    (hc : Covers Ω A) : ParallelPaint Ω (mark A T) axis :=
  (coherent_iff hm hc).mp h.tags

theorem Block.across (h : Block Ω (cols A) T) (hm : MeasurableSet Ω)
    (hc : Covers Ω A) (ha : a ∈ T) (hb : b ∈ cols A) (hn : b ∉ T) :
    a-b ∈ sliding Ω := by
  obtain ⟨u,hu,rfl⟩ := h.1 ha
  obtain ⟨v,hv,rfl⟩ := hb
  apply other_columns hc (h.slide hm hc) (a := ⟨u,hu⟩) (b := ⟨v,hv⟩)
  intro he
  exact hn (mark_iff.mp (he ▸ (mark_iff.mpr ha : mark A T ⟨u,hu⟩ = true)))

end PlanarTiling.Project
