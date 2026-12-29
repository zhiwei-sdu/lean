import PlanarTiling.IntegerModel
import PlanarTiling.Rank

/-! The one-rate case and the converse part of the last paragraph of §13.
Both statements allow changing the complement. -/
noncomputable section
namespace PlanarTiling
open Set

theorem shear_add (r : ℝ) (p q : ℤ × ℤ) :
    shearPoint r (p+q) = shearPoint r p + shearPoint r q := by
  ext <;> simp only [shearPoint,Prod.fst_add,Prod.snd_add,Int.cast_add]
  ring

theorem independent_image (E : Plane ≃ₗ[ℝ] Plane) {u v : Plane} (h : det u v ≠ 0) :
    det (E u) (E v) ≠ 0 := by
  intro hz
  have hn : E u ≠ 0 := by
    intro hu
    have := E.injective (hu.trans (map_zero E).symm)
    exact h (by simp [this,det])
  obtain ⟨c,hc⟩ := parallel hn hz
  have hv := E.injective ((map_smul E c u).trans hc)
  apply h
  rw [← hv]
  simp only [det,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem IntegerModel.one_full {I : Type} [Subsingleton I] (M : IntegerModel I)
    {Λ : Region} (h : M.Realizes Λ) (i : I) : Full Λ := by
  let f := fun z : ℤ × ℤ => M.E (shearPoint (M.slope i) ((M.H:ℤ) • z))
  have hs (z : ℤ × ℤ) (x : Plane) (hx : x ∈ Λ) : x+f z ∈ Λ := by
    obtain ⟨j,p,hp,rfl⟩ := (h.1 x).mp hx
    have e : j = i := Subsingleton.elim _ _
    subst j
    refine (h.1 _).mpr ⟨i,_,(M.stable i p z).mp hp,?_⟩
    exact (congrArg M.E (shear_add _ _ _)).trans (map_add _ _ _)
  have hp (z : ℤ × ℤ) : Period Λ (f z) := by
    intro x
    refine ⟨hs z x,fun hx => ?_⟩
    have e : f z + f (-z) = 0 := by
      unfold f
      rw [← map_add,← shear_add,smul_neg,add_neg_cancel]
      simp [shearPoint]
    simpa only [add_assoc,e,add_zero] using hs (-z) _ hx
  refine ⟨_,_,?_,hp (1,0),hp (0,1)⟩
  apply independent_image
  have hn : (M.H:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr M.positive.ne'
  simp only [det,shearPoint,Prod.smul_fst,Prod.smul_snd]
  simp [hn]

theorem one_of_full {Ω Λ : Region} (ha : Admissible Ω) (hc : Covers Ω Λ) (hf : Full Λ) :
    ∃ Γ, Covers Ω Γ ∧ ∃ M : IntegerModel Unit, M.Realizes Γ := by
  classical
  obtain ⟨u,w,hd,hu,hw⟩ := hf
  let S := Λ ∩ domain u w
  have fs : S.Finite := centers_finite ha hc (domain_bdd _ _)
  letI : Fintype ↥S := fs.fintype
  let B : Rates Unit := ⟨u,w,hd,fun _ => 0,fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  let D : Unit → Type := fun _ => ↥S
  let d : ∀ i, D i → Plane := fun _ z => z.val
  have e (a : ↥S) (m n : ℤ) :
      B.points d (⟨(),a⟩,m,n) = a.val + m • u + n • w := by
    simp [B,Rates.points,Rates.node,Rates.v,d,add_assoc]
  have hi : Function.Injective (B.points d) := by
    rintro ⟨⟨⟨⟩,a⟩,m,n⟩ ⟨⟨⟨⟩,b⟩,r,s⟩ he
    rw [e,e] at he
    obtain ⟨heq,rfl,rfl⟩ := domain_unique hd a.property.2 b.property.2 he
    rw [show a = b from Subtype.ext heq]
  have hr : Λ = range (B.points d) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,m,n,he⟩ := domain_rep hd hu hw hx
      exact ⟨(⟨(),⟨y,hy⟩⟩,m,n),(e _ _ _).trans he⟩
    · rintro ⟨⟨⟨⟨⟩,a⟩,m,n⟩,rfl⟩
      rw [e]
      exact ((hw.int_mul n) _).mp (((hu.int_mul m) _).mp a.property.1)
  exact B.integer_of_indexed ha d (indexed_of_covers hc hi hr)

theorem one_rate_iff {Ω : Region} (ha : Admissible Ω) :
    (∃ Γ, Covers Ω Γ ∧ ∃ M : IntegerModel Unit, M.Realizes Γ) ↔
    ∃ Γ, Covers Ω Γ ∧ Full Γ := by
  constructor
  · rintro ⟨Γ,hg,M,hm⟩
    exact ⟨Γ,hg,M.one_full hm ()⟩
  · rintro ⟨Γ,hg,hf⟩
    exact one_of_full ha hg hf

end PlanarTiling
