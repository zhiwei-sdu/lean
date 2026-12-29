import PlanarTiling.MeasurableColumns
import PlanarTiling.ColorBlocks

/-! Lemma 8.1 with a nonconstant vertical splitting of the given
complement as input, including tiles measurable in the completion. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
open LinearWindow LineMass
variable {Ω A : Region} {K : Type*} {c : ↥A → K}

theorem lemma81_splitting (ha : Admissible Ω) (hc : Covers Ω A)
    (hp : ParallelPaint Ω c axis) (hm : Mixed c) :
    LocFinite (cols A) ∧ LocFinite {t : ℝ | ∃ a ∈ cols A, ∃ b ∈ cols A,
      b ∉ component Ω (cols A) a ∧ t = a-b} := by
  obtain ⟨V,_,hb,hv,he,_⟩ := borel_subtile ha
  have hs := hp.congr he.symm hc.1
  have ht := (coherent_iff hb (hc.congr_tile he)).mpr hs
  obtain ⟨a,b,hne⟩ := hm
  refine lemma81_ae ha hc ⟨_,col_mem a,_,col_mem b,?_⟩
  rw [← component_ae he]
  exact fun h => hne (ht.on_component hb hv h)

end PlanarTiling.Project
