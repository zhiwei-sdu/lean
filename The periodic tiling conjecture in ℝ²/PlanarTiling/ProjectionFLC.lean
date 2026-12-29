import PlanarTiling.CoordinateForms
import PlanarTiling.OrbitKernel

/-! Proposition 10.4, with a periodic projection and a specified
orthonormal coordinate map. -/
noncomputable section
namespace PlanarTiling
open Set Function MeasureTheory
open scoped Pointwise
variable {Ω Λ A : Region} {P : Presentation} {e : Change} {p q : Plane} {t N : ℝ}
open Project

theorem cyclic_line (ht : t ≠ 0) : FLC (AddSubgroup.zmultiples t : Set ℝ) := by
  have hl : LocFinite (AddSubgroup.zmultiples t : Set ℝ) := by
    intro W hw
    have hf := Shift.cyclic_local (show ((t,0) : Plane) ≠ 0 by simp [ht]) _
      (hw.prod (finite_singleton (0:ℝ)).isBounded)
    apply (hf.image Prod.fst).subset
    rintro x ⟨hx,hx'⟩
    obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    exact ⟨(k • t,0),⟨AddSubgroup.mem_zmultiples_iff.mpr ⟨k,by simp⟩,hx',rfl⟩,rfl⟩
  apply hl.mono
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact (AddSubgroup.zmultiples t).sub_mem hx hy

theorem flc_of_residues {S : Set ℝ} (ht : t ≠ 0)
    (h : ∃ D : Set ℝ, D.Finite ∧ ∀ x ∈ S, ∃ d ∈ D, ∃ n : ℤ, x = d + n*t) : FLC S := by
  obtain ⟨D,hD,he⟩ := h
  apply ((cyclic_line ht).add_finite hD).mono
  intro x hx
  obtain ⟨d,hd,n,rfl⟩ := he _ hx
  exact ⟨_,AddSubgroup.mem_zmultiples_iff.mpr ⟨n,rfl⟩,d,hd,by rw [add_comm,zsmul_eq_mul]⟩

theorem Presentation.Realizes.axis_projection (h : P.Realizes Λ)
    (hu : e P.u = (0,t)) (hw : e P.w = (N,0)) :
    Project.cols (e '' Λ) = (AddSubgroup.zmultiples N : Set ℝ) +
      range (fun i => (e (P.offset i)).1) := by
  have he (i : Fin P.n) (a b : ℤ) :
      (e (P.point (i,a,b))).1 = b • N + (e (P.offset i)).1 := by
    simp only [Presentation.point,Presentation.other,map_add,map_zsmul,map_smul,hu,hw,
      Prod.fst_add,Prod.smul_fst,smul_zero,add_zero,zero_add,add_comm]
  rw [h.2]
  ext x
  constructor
  · rintro ⟨_,⟨_,⟨⟨i,a,b⟩,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,AddSubgroup.mem_zmultiples_iff.mpr ⟨b,rfl⟩,_,⟨i,rfl⟩,(he i a b).symm⟩
  rintro ⟨y,hx,_,⟨i,rfl⟩,rfl⟩
  obtain ⟨b,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
  exact ⟨_,⟨_,⟨(i,0,b),rfl⟩,rfl⟩,he i 0 b⟩

theorem proposition104 (Ω : Region) (ht : Tile Ω) :
    ∃ (Γ : Region) (e : Change) (N : ℝ), Covers Ω Γ ∧ OrthogonalMap e ∧
      0 < N ∧ FLC (Project.cols (e '' Γ)) ∧ Repeats (Project.cols (e '' Γ)) N := by
  obtain ⟨Γ,hc,P,hP⟩ := theoremA Ω ht
  obtain ⟨e,t,N,he,_,hN,hu,hw⟩ := P.orthogonal_axes
  refine ⟨Γ,e,N,hc,he,hN,?_⟩
  rw [hP.axis_projection hu hw]
  refine ⟨(cyclic_line hN.ne').add_finite (finite_range _),fun x => ?_⟩
  let L := AddSubgroup.zmultiples N
  have hn : N ∈ L := AddSubgroup.mem_zmultiples _
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨a+N,L.add_mem ha hn,b,hb,by change a+N+b = a+b+N; abel⟩
  rintro ⟨a,ha,b,hb,heq⟩
  change a+b = x+N at heq
  exact ⟨a-N,L.sub_mem ha hn,b,hb,by change a-N+b = x; linarith⟩

end PlanarTiling
