import PlanarTiling.RateClasses
import PlanarTiling.Offsets

/-! Equation (13.1). The linear equivalence sends integer-model coordinates
back into the original plane. Periodicity and disjointness are pointwise. -/
noncomputable section
namespace PlanarTiling
open Set

def shearPoint (r : ℝ) (p : ℤ × ℤ) : Plane := (p.1,(p.2:ℝ)+r*p.1)

structure IntegerModel (I : Type) where
  E : Plane ≃ₗ[ℝ] Plane
  H : ℕ
  positive : 0 < H
  slope : I → ℝ
  apart : ∀ i j, i ≠ j → ∀ q : ℚ, slope i - slope j ≠ (q:ℝ)
  sites : I → Set (ℤ × ℤ)
  stable : ∀ i p z, p ∈ sites i ↔ p + (H:ℤ) • z ∈ sites i

def IntegerModel.Realizes {I : Type} (M : IntegerModel I) (Λ : Region) : Prop :=
  (∀ x, x ∈ Λ ↔ ∃ i, ∃ p ∈ M.sites i, M.E (shearPoint (M.slope i) p) = x) ∧
  ∀ i j, ∀ p ∈ M.sites i, ∀ q ∈ M.sites j,
    shearPoint (M.slope i) p = shearPoint (M.slope j) q → i = j

def IntegerForm (Ω : Region) : Prop :=
  ∃ Λ, Covers Ω Λ ∧ ∃ (I : Type) (_ : Finite I) (M : IntegerModel I), M.Realizes Λ

def Proposition13 : Prop := ∀ Ω, Tile Ω → IntegerForm Ω

theorem scaled_frame {w u : Plane} (h : det w u ≠ 0) {m : ℕ} (hm : 0 < m) :
    ∃ E : Plane ≃ₗ[ℝ] Plane, ∀ z, (m:ℝ) • E z = frame w u z := by
  have hn : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let E : Plane ≃ₗ[ℝ] Plane := {
    toFun := fun z => (m:ℝ)⁻¹ • frame w u z
    invFun := fun z => coords w u ((m:ℝ) • z)
    left_inv := fun z => by dsimp only; rw [smul_inv_smul₀ hn,coords_frame h z]
    right_inv := fun z => by dsimp only; rw [frame_coords h,inv_smul_smul₀ hn]
    map_add' := by
      intro a b
      simp only [frame,Prod.fst_add,Prod.snd_add,add_smul,smul_add]
      ac_rfl
    map_smul' := by
      intro c a
      simp only [frame,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply,
        mul_smul,← smul_add]
      rw [smul_comm (m:ℝ)⁻¹ c] }
  exact ⟨E,fun _ => smul_inv_smul₀ hn _⟩

namespace Rates
variable {I : Type} {D : I → Type} (B : Rates I) {Ω : Region}

def code (m : ℕ) (z : Label D × Bool → ℤ) (q : Label D × ℤ × ℤ) : ℤ × ℤ :=
  (z (q.1,true),z (q.1,false)) + (m:ℤ) • (q.2.2,q.2.1)

def sitesAt (m : ℕ) (z : Label D × Bool → ℤ) (i : I) : Set (ℤ × ℤ) :=
  {p | ∃ j : D i, ∃ a, code m z (⟨i,j⟩,a) = p}

theorem sitesAt_stable (m : ℕ) (z : Label D × Bool → ℤ) (i : I) (p t : ℤ × ℤ) :
    p ∈ sitesAt m z i ↔ p + (m:ℤ) • t ∈ sitesAt m z i := by
  constructor
  · rintro ⟨j,⟨a,b⟩,rfl⟩
    refine ⟨j,(a+t.2,b+t.1),?_⟩
    change _ + (m:ℤ) • ((b,a)+t) = (_ + (m:ℤ) • (b,a)) + (m:ℤ) • t
    rw [smul_add,add_assoc]
  · rintro ⟨j,⟨a,b⟩,e⟩
    refine ⟨j,(a-t.2,b-t.1),?_⟩
    change _ + (m:ℤ) • ((b,a)-t) = p
    rw [smul_sub,← add_sub_assoc]
    exact sub_eq_of_eq_add e

theorem encoded {m : ℕ} (hm : 0 < m) {x : Vector D}
    {z : Label D × Bool → ℤ} (hz : ∀ a, (m:ℝ)*x a = z a)
    {E : Plane ≃ₗ[ℝ] Plane} (he : ∀ p, (m:ℝ) • E p = frame B.w B.u p)
    (q : Label D × ℤ × ℤ) :
    E (shearPoint (B.s q.1.1) (code m z q)) = B.points (B.offset x) q := by
  have hi : Function.Injective (fun p : Plane => (m:ℝ) • p) :=
    Function.LeftInverse.injective (g := fun p : Plane => (m:ℝ)⁻¹ • p)
      fun _ => inv_smul_smul₀ (by positivity : (m:ℝ) ≠ 0) _
  apply hi
  dsimp only
  rw [he]
  simp only [points,offset,node,v,frame,shearPoint,code,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,Int.cast_add,← hz]
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  all_goals simp only [zsmul_eq_mul,Int.cast_mul,Int.cast_natCast]
  all_goals ring

theorem model_of_grid (ha : Admissible Ω) {m : ℕ} (hm : 0 < m) {x : Vector D}
    (h : Indexed Ω (B.points (B.offset x)))
    (hz : ∀ a, ∃ t : ℤ, (m:ℝ)*x a = t) :
    ∃ M : IntegerModel I, M.Realizes (range (B.points (B.offset x))) := by
  choose z hzz using hz
  have hd : det B.w B.u ≠ 0 := by
    rw [show det B.w B.u = -det B.u B.w by unfold det; ring]
    exact neg_ne_zero.mpr B.hd
  obtain ⟨E,he⟩ := scaled_frame hd hm
  let M : IntegerModel I := ⟨E,m,hm,B.s,B.apart,sitesAt m z,sitesAt_stable m z⟩
  have hh := B.encoded hm hzz he
  refine ⟨M,?_,?_⟩
  · intro y
    constructor
    · rintro ⟨⟨⟨i,j⟩,a⟩,rfl⟩
      exact ⟨i,_,⟨j,a,rfl⟩,hh (⟨i,j⟩,a)⟩
    · rintro ⟨i,p,⟨j,a,rfl⟩,rfl⟩
      exact ⟨(⟨i,j⟩,a),(hh _).symm⟩
  · rintro i j _ ⟨k,a,rfl⟩ _ ⟨l,b,rfl⟩ hq
    have eq := (hh (⟨i,k⟩,a)).symm.trans ((congrArg E hq).trans (hh (⟨j,l⟩,b)))
    exact congrArg (fun p : Label D × ℤ × ℤ => p.1.1) (h.injective ha eq)

theorem integer_of_indexed [Fintype I] [∀ i, Fintype (D i)] (ha : Admissible Ω)
    (d : ∀ i, D i → Plane) (h : Indexed Ω (B.points d)) :
    ∃ Λ, Covers Ω Λ ∧ ∃ M : IntegerModel I, M.Realizes Λ := by
  obtain ⟨x,m,hx,hm,hz⟩ := B.grid_offsets ha d h
  exact ⟨_,hx.covers,B.model_of_grid ha hm hx hz⟩

end Rates

theorem integer_of_presentation {Ω Λ : Region} (ha : Admissible Ω) (hc : Covers Ω Λ)
    {P : Presentation} (hp : P.Realizes Λ) : IntegerForm Ω := by
  obtain ⟨I,hI,B,D,hD,d,h⟩ := Rates.classify P (indexed_of_covers hc hp.1 hp.2)
  letI := Fintype.ofFinite I
  letI : ∀ i, Fintype (D i) := fun i => Fintype.ofFinite (D i)
  obtain ⟨Γ,hg,M,he⟩ := B.integer_of_indexed ha d h
  exact ⟨Γ,hg,I,hI,M,he⟩

theorem proposition13_of_A (hA : TheoremA) : Proposition13 := by
  intro Ω ht
  obtain ⟨Λ,hc,P,hp⟩ := hA Ω ht
  exact integer_of_presentation ht.1 hc hp

end PlanarTiling
