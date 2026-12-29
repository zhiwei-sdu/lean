import PlanarTiling.CommonSublattice
import PlanarTiling.CoordinateForms

/-! The minimum is over every finite lattice-coset representation of
every complement. No disjointness or choice of preferred axes is assumed. -/
noncomputable section
namespace PlanarTiling
open Set Function MeasureTheory
open scoped Pointwise
variable {Ω Λ A : Region} {P : Presentation} {e : Change} {p q : Plane} {t N : ℝ}

def classCounts (Ω : Region) : Set ℕ :=
  {r | ∃ (n : ℕ) (a u v : Fin n → Plane), (∀ i, det (u i) (v i) ≠ 0) ∧
    Covers Ω (cosets a u v) ∧ (range (fun i => rationalSpan (lattice (u i) (v i)))).ncard = r}

theorem star_many_classes {n : ℕ} {a u v : Fin n → Plane}
    (hd : ∀ i, det (u i) (v i) ≠ 0) (hc : Covers starTile (cosets a u v)) :
    2 ≤ (range (fun i => rationalSpan (lattice (u i) (v i)))).ncard := by
  let c := fun i => rationalSpan (lattice (u i) (v i))
  obtain ⟨x,y,⟨hy,_⟩,_⟩ := hc.2.exists
  obtain ⟨j,_⟩ := mem_iUnion.mp hy
  change 1 < (range c).ncard
  rw [one_lt_ncard_iff (finite_range _)]
  by_contra! hn
  exact star_no_full _ hc (full_of_commensurable a (hd j)
    (fun i => hn _ _ (mem_range_self i) (mem_range_self j)))

theorem Presentation.Realizes.cosets_eq (h : P.Realizes Λ) :
    cosets P.offset (fun _ => P.u) P.other = Λ := by
  rw [h.2]
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,⟨a,b,rfl⟩,rfl⟩ := mem_iUnion.mp hx
    exact ⟨(i,a,b),by simp only [point,add_assoc]⟩
  rintro ⟨⟨i,a,b⟩,rfl⟩
  exact mem_iUnion.mpr ⟨i,_,⟨a,b,rfl⟩,by simp only [point,add_assoc]⟩

theorem star_min_classes : IsLeast (classCounts starTile) 2 := by
  constructor
  · obtain ⟨Γ,hc,P,hP,L,K,hn,he⟩ := star_sharp.2.2.2.1
    rw [← hP.cosets_eq] at hc
    refine ⟨P.n,P.offset,fun _ => P.u,P.other,P.full_rank,hc,le_antisymm ?_
      (star_many_classes P.full_rank hc)⟩
    change (range (rationalSpan ∘ fun i => lattice P.u (P.other i))).ncard ≤ 2
    rw [range_comp,he]
    exact (ncard_image_le (finite_singleton K |>.insert L)).trans (ncard_pair hn).le
  rintro _ ⟨n,a,u,v,hd,hc,rfl⟩
  exact star_many_classes hd hc

end PlanarTiling
