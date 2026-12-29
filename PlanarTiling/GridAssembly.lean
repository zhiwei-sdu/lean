import PlanarTiling.StableComplexity
import PlanarTiling.LoneLayer
import PlanarTiling.StableStrip
import PlanarTiling.DenseComponents
import PlanarTiling.ComponentPeriod

/-! From a stable periodic projection to the asserted normal form.
This step uses only large components and one copied column. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}
variable {Z : Set ℝ} {t : ℝ} {I : Type*} {d₀ : I → ℝ}


def GoodProjection (Ω : Region) : Prop :=
  ∃ (A : Region) (t : ℝ), Covers Ω A ∧ LocFinite (cols A) ∧ StableProjection A ∧
    0 < t ∧ Repeats (cols A) t

theorem residues_of_cols (hl : LocFinite (cols A)) (ht : 0 < t) (hr : Repeats (cols A) t)
    (T : Set ℝ) : Shift.finiteAbscissae (part A T) t := by
  refine ⟨_,baseZ_finite hl t,?_⟩
  intro p hp
  obtain ⟨n,hn,_⟩ := Strip.offset_unique ht p.1
  refine ⟨_,⟨(hr.int _ n).mp ⟨p,hp.1,rfl⟩,hn⟩,-n,?_⟩
  rw [Int.cast_neg,neg_mul]
  abel

theorem GoodProjection.normal (h : GoodProjection Ω) (ha : Admissible Ω)
    (hm : MeasurableSet Ω) : NormalForm Ω := by
  classical
  obtain ⟨A,t,hc,hl,hs,ht,hr⟩ := h
  have hf := finitely_many_long ha hl
  obtain ⟨n,hn,hp⟩ := common_components hr hf
  have hpos : 0 < (n:ℝ)*t := mul_pos (by positivity) ht
  have hrep := hr.nat n
  have hf' : (pieces Ω (cols A)).Finite := hf.insert _
  letI := hf'.fintype
  apply Strip.combine ha hpos (bands_partition ha hm hc)
  rintro ⟨T,hT⟩
  rcases hT with rfl|hT
  · exact Or.inr (lone_layer ha hm hc hl hrep)
  obtain ⟨R,hR,hD⟩ := dense_parts ha hm
  exact Or.inl ⟨band_period (hp T hT) Ω,part A T,⟨R,hR,hD A hc T hT⟩,
    hs.component_flc ha hm hc hl hpos hrep hT (hp _ hT),
    residues_of_cols hl hpos hrep T,(large_block hT).solves hm hc⟩

end PlanarTiling.Project
