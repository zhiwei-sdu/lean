import PlanarTiling.ComponentPeriod

/-! The strip index set consists of all unbounded components and
one extra class collecting all isolated columns. This last class
may be empty and will have the empty periodic centre set. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}

def pieces (Ω : Region) (S : Set ℝ) : Set (Set ℝ) :=
  insert (lone Ω S) (Large Ω S)

theorem lone_block (Ω : Region) (S : Set ℝ) : Block Ω S (lone Ω S) := by
  refine ⟨lone_subset _ _,?_⟩
  intro x hx y hy ht
  have h : Isolated Ω S x := hx
  have he : y = x := h.2 x rfl y hy ht
  exact he.symm ▸ hx

theorem piece_block (h : T ∈ pieces Ω S) : Block Ω S T := by
  rcases h with rfl|h
  · exact lone_block _ _
  exact large_block h

theorem lone_not_large (hx : x ∈ lone Ω S) (hT : T ∈ Large Ω S) : x ∉ T := by
  intro ht
  have he : T = {x} := (large_member hT ht).symm.trans (isolated_component hx)
  obtain ⟨z,hz,hz'⟩ := hT.2.2 x
  have e : z = x := he.subset hz
  exact hz'.ne e.symm

theorem piece_unique (h : T ∈ pieces Ω S) (g : U ∈ pieces Ω S)
    (hx : x ∈ T) (hy : x ∈ U) : T = U := by
  rcases h with rfl|h <;> rcases g with rfl|g
  · rfl
  · exact (lone_not_large hx g hy).elim
  · exact (lone_not_large hy h hx).elim
  exact (large_member h hx).symm.trans (large_member g hy)

theorem piece_contains (ha : Admissible Ω) (hm : MeasurableSet Ω) (hc : Covers Ω A)
    (hx : x ∈ cols A) : ∃ T ∈ pieces Ω (cols A), x ∈ T := by
  rcases column_cases ha hm hc hx with h|h
  · exact ⟨_,mem_insert _ _,h⟩
  exact ⟨_,mem_insert_of_mem _ h,member_self _ hx⟩

theorem bands_partition (ha : Admissible Ω) (hm : MeasurableSet Ω) (hc : Covers Ω A) :
    Strip.Partition (fun T : ↥(pieces Ω (cols A)) => band Ω T.val) := by
  filter_upwards [typical_ae hm hc] with p hp
  obtain ⟨z,⟨hz,hz'⟩,_⟩ := hp.2.2
  have he (T : ↥(pieces Ω (cols A))) : p.1 ∈ band Ω T.val ↔ z.1 ∈ T.val :=
    hp.band_iff (piece_block T.property) hz hz'
  obtain ⟨T,hT,ht⟩ := piece_contains ha hm hc (col_mem (A := A) ⟨z,hz⟩)
  exact ⟨⟨T,hT⟩,(he _).mpr ht,fun U hu =>
    Subtype.ext (piece_unique U.property hT ((he U).mp hu) ht)⟩

end PlanarTiling.Project
