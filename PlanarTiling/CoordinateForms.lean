import PlanarTiling.GroupedCosets

/-! Coordinate versions of Theorems A, B and Proposition 13.1. -/
noncomputable section
namespace PlanarTiling
open Set Function MeasureTheory
open scoped Pointwise
variable {Ω Λ A : Region} {P : Presentation} {e : Change} {p q : Plane} {t N : ℝ}

theorem theoremA_axes (Ω : Region) (ht : Tile Ω) :
    ∃ (Γ : Region) (e : Change) (t N : ℝ) (S : Set Region) (D : Region → Region),
      Covers Ω Γ ∧ OrthogonalMap e ∧ Covers (e '' Ω) (e '' Γ) ∧
      AxisForm (e '' Γ) t N S D := by
  obtain ⟨Γ,hc,P,hP⟩ := theoremA Ω ht
  obtain ⟨e,t,N,he,hv,hw,hu,hd⟩ := P.orthogonal_axes
  exact ⟨Γ,e,t,N,_,_,hc,he,e.covers hc,hP.axes hv hw hu hd⟩

theorem theoremB_axes :
    Admissible starTile ∧ RectangleUnion starTile ∧ volume starTile = 1/105 ∧
    (∃ (Γ : Region) (e : Change) (t N : ℝ) (L K : Region) (D : Region → Region),
      Covers starTile Γ ∧ OrthogonalMap e ∧ Covers (e '' starTile) (e '' Γ) ∧ L ≠ K ∧
      AxisForm (e '' Γ) t N {L,K} D) ∧
    ∀ Λ, Covers starTile Λ → ¬ Full Λ := by
  obtain ⟨ha,hr,hv,⟨Γ,hc,P,hP,h2⟩,hbad⟩ := star_sharp
  obtain ⟨e,t,N,he,ht,hN,hu,hw⟩ := P.orthogonal_axes
  obtain ⟨L,K,hd,heq⟩ := Presentation.two_axes h2 e
  exact ⟨ha,hr,hv,⟨Γ,e,t,N,L,K,P.reps e,hc,he,e.covers hc,hd,
    heq ▸ hP.axes ht hN hu hw⟩,hbad⟩

theorem shearPoint_injective (r : ℝ) : Injective (shearPoint r) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  simp only [shearPoint,Prod.mk.injEq,Int.cast_inj] at he
  obtain ⟨rfl,h⟩ := he
  exact Prod.ext rfl (Int.cast_injective (add_right_cancel h))

theorem integer_coordinates {I : Type} {M : IntegerModel I} (h : M.Realizes Λ) :
    (M.E.symm.toContinuousLinearEquiv : Change) '' Λ =
      ⋃ i, shearPoint (M.slope i) '' M.sites i := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨i,p,hp,rfl⟩ := (h.1 y).mp hy
    exact mem_iUnion.mpr ⟨i,_,hp,(M.E.symm_apply_apply _).symm⟩
  intro hx
  obtain ⟨i,p,hp,rfl⟩ := mem_iUnion.mp hx
  exact ⟨_,(h.1 _).mpr ⟨i,p,hp,rfl⟩,M.E.symm_apply_apply _⟩

theorem proposition131 (Ω : Region) (ht : Tile Ω) :
    ∃ (e : Change) (I : Type) (_ : Finite I) (H : ℕ) (γ : I → ℝ) (B : I → Set (ℤ × ℤ)),
      0 < H ∧ (∀ i j, i ≠ j → ∀ q : ℚ, γ i - γ j ≠ (q:ℝ)) ∧
      (∀ i, B i + (fun z => (H:ℤ) • z) '' (univ : Set (ℤ × ℤ)) = B i) ∧
      Covers (e '' Ω) (⋃ i, shearPoint (γ i) '' B i) ∧
      ∀ i j, ∀ p ∈ B i, ∀ q ∈ B j, shearPoint (γ i) p = shearPoint (γ j) q →
        i = j ∧ p = q := by
  obtain ⟨Λ,hc,I,hf,M,hM⟩ := proposition13 Ω ht
  let e : Change := M.E.symm.toContinuousLinearEquiv
  refine ⟨e,I,hf,M.H,M.slope,M.sites,M.positive,M.apart,?_,?_,?_⟩
  · intro i
    ext p
    constructor
    · intro hp
      obtain ⟨u,hu,_,⟨z,_,rfl⟩,rfl⟩ := mem_add.mp hp
      exact (M.stable i u z).mp hu
    exact fun hp => mem_add.mpr ⟨p,hp,_,⟨0,mem_univ _,rfl⟩,by simp⟩
  · rw [← integer_coordinates hM]
    exact e.covers hc
  intro i j p hp q hq he
  obtain rfl := hM.2 i j p hp q hq he
  exact ⟨rfl,shearPoint_injective _ he⟩

end PlanarTiling
