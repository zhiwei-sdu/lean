import PlanarTiling.UnitFrame

/-! Equation (1.1) grouped by the actual lattices, including uniqueness
of the lattice, the representative and the lattice point. -/
noncomputable section
namespace PlanarTiling
open Set Function MeasureTheory
open scoped Pointwise
variable {Ω Λ A : Region} {P : Presentation} {e : Change} {p q : Plane} {t N : ℝ}

structure AxisForm (B : Region) (t N : ℝ) (S : Set Region) (D : Region → Region) : Prop where
  vertical : 0 < t
  horizontal : 0 < N
  finite : S.Finite
  nonempty : S.Nonempty
  shape : ∀ L ∈ S, ∃ s : ℝ, L = lattice (0,t) (N,s)
  letters : ∀ L ∈ S, (D L).Finite ∧ (D L).Nonempty
  sets : B = ⋃ L ∈ S, D L + L
  unique : ∀ L ∈ S, ∀ K ∈ S, ∀ a ∈ D L, ∀ b ∈ D K, ∀ p ∈ L, ∀ q ∈ K,
    a + p = b + q → L = K ∧ a = b ∧ p = q
  period : Period B (0,t)

theorem Change.period_image (e : Change) (h : Period A p) : Period (e '' A) (e p) := by
  intro x
  rw [e.image]
  simpa only [mem_preimage,map_add,ContinuousLinearEquiv.symm_apply_apply] using
    (show e.symm x ∈ A ↔ e.symm (x + e p) ∈ A by
      rw [map_add,ContinuousLinearEquiv.symm_apply_apply]; exact h _)

theorem Change.map_lattice (e : Change) (p q : Plane) :
    e '' lattice p q = lattice (e p) (e q) := by
  ext x
  constructor
  · rintro ⟨_,⟨a,b,rfl⟩,rfl⟩
    exact ⟨a,b,by rw [map_add,map_zsmul,map_zsmul]⟩
  rintro ⟨a,b,rfl⟩
  exact ⟨_,⟨a,b,rfl⟩,by rw [map_add,map_zsmul,map_zsmul]⟩

namespace Presentation

def axisLattice (P : Presentation) (e : Change) (i : Fin P.n) : Region :=
  e '' lattice P.u (P.other i)

def reps (P : Presentation) (e : Change) (L : Region) : Region :=
  (e ∘ P.offset) '' {i | P.axisLattice e i = L}

theorem two_axes (h : P.Two) (e : Change) :
    ∃ L K, L ≠ K ∧ range (P.axisLattice e) = {L,K} := by
  obtain ⟨L,K,hne,he⟩ := h
  refine ⟨e '' L,e '' K,fun h => hne (Set.image_injective.mpr e.injective h),?_⟩
  change range (Set.image e ∘ (fun i => lattice P.u (P.other i))) = _
  rw [range_comp,he,image_pair]

theorem grouped_sets (h : P.Realizes Λ) (e : Change) :
    e '' Λ = ⋃ L ∈ range (P.axisLattice e), P.reps e L + L := by
  rw [h.2]
  ext x
  constructor
  · rintro ⟨_,⟨⟨i,a,b⟩,rfl⟩,rfl⟩
    refine mem_iUnion₂.mpr ⟨_,⟨i,rfl⟩,mem_add.mpr ⟨_,⟨i,rfl,rfl⟩,_,⟨_,⟨a,b,rfl⟩,rfl⟩,?_⟩⟩
    simp only [comp_apply,point,map_add,add_assoc]
  intro hx
  obtain ⟨L,_,hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨_,⟨i,hi,rfl⟩,p,hp,rfl⟩ := mem_add.mp hx
  rw [← show P.axisLattice e i = L from hi] at hp
  obtain ⟨_,⟨a,b,rfl⟩,rfl⟩ := hp
  exact ⟨_,⟨(i,a,b),rfl⟩,by simp only [comp_apply,point,map_add,add_assoc]⟩

theorem Realizes.axes (h : P.Realizes Λ) (ht : 0 < t) (hN : 0 < N)
    (hu : e P.u = (0,t)) (hw : e P.w = (N,0)) :
    AxisForm (e '' Λ) t N (range (P.axisLattice e)) (P.reps e) := by
  refine ⟨ht,hN,finite_range _,⟨_,⟨⟨0,P.positive⟩,rfl⟩⟩,?_,?_,grouped_sets h e,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    refine ⟨P.shear i * t,?_⟩
    simp [axisLattice,e.map_lattice,other,map_add,map_smul,hu,hw]
  · rintro _ ⟨i,rfl⟩
    exact ⟨(toFinite _).image _,_,i,rfl,rfl⟩
  · rintro L _ K _ _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ p hp q hq he
    change P.axisLattice e i = L at hi
    change P.axisLattice e j = K at hj
    subst L K
    obtain ⟨_,⟨a,b,rfl⟩,rfl⟩ := hp
    obtain ⟨_,⟨c,d,rfl⟩,rfl⟩ := hq
    have ht : (i,a,b) = (j,c,d) := h.1 (e.injective (by
      simpa only [point,comp_apply,map_add,add_assoc] using he))
    cases ht
    exact ⟨rfl,rfl,rfl⟩
  rw [← hu,h.2]
  exact e.period_image P.common

end Presentation
end PlanarTiling
