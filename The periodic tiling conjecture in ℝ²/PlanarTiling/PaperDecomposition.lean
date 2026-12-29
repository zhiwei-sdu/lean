import PlanarTiling.PaperLayers

/-! # Proposition 4.1

Extract the nonempty layers, prove disjointness from uniqueness of
labels and keep a single finite set of residue representatives.
-/
noncomputable section
namespace PlanarTiling.Paper
open Set Function MeasureTheory Project Shift Strip

/-- Proposition 4.1 (`prop:decomposition`), derived using the periodic
projection theorem. The individual pieces obtained here are even fully
periodic. Empty layers are omitted before asserting relative density. -/
theorem proposition41 (E : Region) (ht : Tile E) :
    ∃ (e : Change) (T : ℝ) (A : Region) (I : Type) (_ : Finite I)
        (B : I → Region) (U : I → Set ℝ),
      OrthogonalMap e ∧ 0 < T ∧ Covers (e '' E) A ∧ finiteAbscissae A T ∧
      A = ⋃ i, B i ∧ Pairwise (Disjoint on B) ∧
      ∀ i, DenseSites (B i) ∧ FLC (B i) ∧ Full (B i) ∧ MeasurableSet (U i) ∧
        Repeats (U i) T ∧ Solves (e '' E) (lamp (B i)) (lamp (strip (U i))) := by
  classical
  obtain ⟨Γ,e,_,hc,he,_,hl,_⟩ := proposition104 E ht
  have ha := e.admissible ht.1
  obtain ⟨V,_,hm,hv,hve,hcov⟩ := borel_subtile ha
  have hg := LineMass.projection_period.first V hv hm ⟨_,(hcov _).mpr (e.covers hc),hl⟩
  obtain ⟨T,I,hI,L,hpos,hp,h⟩ := projected_layers hv hm hg
  have valid (i : I) := valid_congr (L i) hve (h i).1
  have indexed := entry_indexed L ha valid hp
  have inj := indexed.injective ha
  let J := {i : I // (L i).A.Nonempty}
  let B (i : J) := (L i.val).A
  let U (i : J) := (L i.val).U
  refine ⟨e,T,range (entry L),J,inferInstance,B,U,he,hpos,indexed.covers,?_,?_,?_,?_⟩
  · refine ⟨_,finite_range (fun q : Label L => q.2.val.1),?_⟩
    rintro _ ⟨⟨⟨i,a⟩,m,n⟩,rfl⟩
    refine ⟨_,⟨⟨i,a⟩,rfl⟩,n,?_⟩
    simp [entry,Layer.node,zsmul_eq_mul]
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨⟨⟨i,a⟩,m,n⟩,rfl⟩
      have hx : (L i).node (a,n,m) ∈ (L i).A := by
        rw [← (L i).points]
        exact ⟨_,rfl⟩
      exact ⟨⟨i,_,hx⟩,hx⟩
    rintro ⟨i,hi⟩
    change x ∈ (L i.val).A at hi
    rw [← (L i.val).points] at hi
    obtain ⟨⟨a,n,m⟩,rfl⟩ := hi
    exact ⟨(⟨i.val,a⟩,m,n),rfl⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    change x ∈ (L i.val).A at hi
    change x ∈ (L j.val).A at hj
    rw [← (L i.val).points] at hi
    rw [← (L j.val).points] at hj
    obtain ⟨⟨a,n,m⟩,ha'⟩ := hi
    obtain ⟨⟨b,r,s⟩,hb'⟩ := hj
    have eq : entry L (⟨i.val,a⟩,m,n) = entry L (⟨j.val,b⟩,s,r) := ha'.trans hb'.symm
    exact hij (Subtype.ext (congrArg (fun q : Label L × ℤ × ℤ => q.1.1) (inj eq)))
  · intro i
    have hf : Full (B i) := ⟨_,_,(L i.val).independent,(L i.val).vert,(L i.val).side⟩
    exact ⟨layer_dense _ i.property,full_flc (L i.val).loc hf,hf,
      (h i.val).2.1,(h i.val).2.2,valid i.val⟩

end PlanarTiling.Paper
