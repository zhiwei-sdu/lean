import PlanarTiling.ReflectionConflict

/-! The extreme column is an entire connected component. The
argument uses the reflected section itself and needs neither
Fourier coefficients nor asymptotic averages. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}
variable {Z : Set ℝ} {t : ℝ} {I : Type*} {d₀ : I → ℝ}

def Isolated (Ω : Region) (S : Set ℝ) (b : ℝ) : Prop := Block Ω S {b}

theorem Isolated.mem (h : Isolated Ω S b) : b ∈ S := h.1 (mem_singleton b)

theorem Fills.isolated (h : Fills Ω (levels A b)) (hc : Covers Ω A)
    (hb : b ∈ cols A) : Isolated Ω (cols A) b := by
  refine ⟨singleton_subset_iff.mpr hb,?_⟩
  rintro u hu _ ⟨a,ha,rfl⟩ he
  have hu' : u = b := hu
  subst u
  have ht := Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) hc.2
  obtain ⟨x,⟨hx,hx'⟩,hy,hs⟩ := (he.and_eventually
    (ht.and ((measurePreserving_sub_right volume b).quasiMeasurePreserving.ae h))).exists
  obtain ⟨y,h₁,h₂,z,⟨hz,hz'⟩,_⟩ :=
    (((line_hit a x).mp hx').and_eventually (hy.and (hs hx))).exists
  exact congrArg Prod.fst (h₂.unique ⟨ha,h₁⟩ ⟨hz,hz'⟩)

theorem isolated_component (h : Isolated Ω S b) : component Ω S b = {b} := by
  apply Subset.antisymm
  · exact Block.contains h (mem_singleton b)
  exact singleton_subset_iff.mpr (member_self Ω h.mem)

theorem isolated_fills (hm : MeasurableSet Ω) (hc : Covers Ω A)
    (h : Isolated Ω (cols A) b) : Fills Ω (levels A b) := by
  filter_upwards [line_typical hm hc b] with x hx hx'
  exact alone_section h (mem_singleton b) hx' (fun _ h' hn => (hn h').elim) hx

theorem singleton_edge (b : ℝ) : Extreme {b} b :=
  ⟨rfl,1,1,abs_one,one_pos,fun _ h hn => (hn h).elim⟩

theorem one_sided_component (ha : Admissible Ω) (hm : MeasurableSet Ω) (hc : Covers Ω A)
    (hb : b ∈ cols A) (hn : ¬ Long (component Ω (cols A) b)) :
    Isolated Ω (cols A) b := by
  have h := component_block Ω (cols A) b
  obtain ⟨a,he⟩ := h.extreme ha hm hc ⟨b,member_self _ hb⟩ hn
  obtain ⟨_,_,hp,hs⟩ := edge_steps ha hm
  obtain ⟨t,ht,hp'⟩ := hs _ hc _ h a he
  have hi := (h.fills ha hm hc he (hp _ ht) hp').isolated hc (h.1 he.1)
  have heq : b = a := Block.contains hi (mem_singleton a) (component_back hb he.1)
  rwa [heq]

theorem column_cases (ha : Admissible Ω) (hm : MeasurableSet Ω) (hc : Covers Ω A)
    (hb : b ∈ cols A) :
    Isolated Ω (cols A) b ∨ component Ω (cols A) b ∈ Large Ω (cols A) := by
  by_cases h : Long (component Ω (cols A) b)
  · exact Or.inr ⟨⟨b,hb,rfl⟩,h⟩
  exact Or.inl (one_sided_component ha hm hc hb h)

end PlanarTiling.Project
