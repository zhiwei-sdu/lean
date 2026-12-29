import PlanarTiling.Example
import PlanarTiling.Moments
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A rational left inverse to an injective horizontal projection would
give two planar labels. Their common zero conditions would put both
(1,0) and (α,0) in the rational span of the lattice basis. -/
noncomputable section
namespace PlanarTiling.Corner

theorem alpha_ne_rat (q : ℚ) : alpha ≠ (q:ℝ) := by
  intro h
  rw [alpha, Rat.cast_def] at h
  have hd : (q.den:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  apply Construction.sqrt_two_times_int (Int.natCast_ne_zero.mpr q.den_ne_zero) (2*q.num)
  push_cast
  field_simp at h
  linarith only [h]

def evalPair (a b : ℝ) : ℚ × ℚ →ₗ[ℚ] ℝ where
  toFun p := (p.1:ℝ)*a + (p.2:ℝ)*b
  map_add' p q := by simp only [Prod.fst_add,Prod.snd_add,Rat.cast_add]; ring
  map_smul' c p := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Rat.cast_mul,Rat.smul_def,
      RingHom.id_apply]
    ring

variable {u v : Plane} {Λ : Region}

private theorem no_two_horizontal (hd : det u v ≠ 0) (p q : ℚ × ℚ)
    (h1 : evalPair u.1 v.1 p = 1) (h2 : evalPair u.2 v.2 p = 0)
    (h3 : evalPair u.1 v.1 q = alpha) (h4 : evalPair u.2 v.2 q = 0) : False := by
  simp only [evalPair,LinearMap.coe_mk,AddHom.coe_mk] at h1 h2 h3 h4
  have x : (q.1:ℝ) = alpha * p.1 := by
    apply mul_right_cancel₀ hd
    unfold det
    linear_combination v.2*h3 - v.1*h4 - alpha*v.2*h1 + alpha*v.1*h2
  have y : (q.2:ℝ) = alpha * p.2 := by
    apply mul_right_cancel₀ hd
    unfold det
    linear_combination u.1*h4 - u.2*h3 - alpha*u.1*h2 + alpha*u.2*h1
  by_cases h : p.1 = 0
  · have hp : (p.2:ℝ) ≠ 0 := by intro he; simp [he,h] at h1
    apply alpha_ne_rat (q.2/p.2)
    rw [Rat.cast_div,eq_div_iff hp,y]
  · have hp : (p.1:ℝ) ≠ 0 := by exact_mod_cast h
    apply alpha_ne_rat (q.1/p.1)
    rw [Rat.cast_div,eq_div_iff hp,x]

theorem projection_not_injective (hd : det u v ≠ 0)
    (h : ∀ ρ : ℝ →ₗ[ℚ] ℝ, ρ u.1 + u.2 = 0 → ρ v.1 + v.2 = 0 →
      ρ 1 = 0 ∧ ρ alpha = 0) :
    ¬ Function.Injective (evalPair u.1 v.1) := by
  intro hi
  let X := evalPair u.1 v.1
  let Y := evalPair u.2 v.2
  obtain ⟨S,hS⟩ := X.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have he (p : ℚ × ℚ) : S (X p) = p := LinearMap.congr_fun hS p
  have hu : S u.1 = (1,0) := by simpa [X,evalPair] using he (1,0)
  have hv : S v.1 = (0,1) := by simpa [X,evalPair] using he (0,1)
  let f := -(Y.comp S)
  let g := f + LinearMap.id - X.comp S
  have hf := h f (by simp [f,hu,Y,evalPair]) (by simp [f,hv,Y,evalPair])
  have hg := h g (by simp [g,f,hu,X,Y,evalPair]) (by simp [g,f,hv,X,Y,evalPair])
  have at_x (x : ℝ) (a : f x = 0) (b : g x = 0) : X (S x) = x ∧ Y (S x) = 0 := by
    change -Y (S x) = 0 at a
    change -Y (S x) + x - X (S x) = 0 at b
    constructor <;> linarith only [a,b]
  obtain ⟨e1,e2⟩ := at_x 1 hf.1 hg.1
  obtain ⟨e3,e4⟩ := at_x alpha hf.2 hg.2
  exact no_two_horizontal hd _ _ e1 e2 e3 e4

theorem dependence (hu : u.1 ≠ 0) (hi : ¬ Function.Injective (evalPair u.1 v.1)) :
    ∃ q : ℚ, v.1 = (q:ℝ)*u.1 := by
  by_contra h
  apply hi
  intro p q eq
  change (p.1:ℝ)*u.1 + (p.2:ℝ)*v.1 = (q.1:ℝ)*u.1 + (q.2:ℝ)*v.1 at eq
  by_cases e : p.2 = q.2
  · rw [e] at eq
    exact Prod.ext (Rat.cast_inj.mp (mul_right_cancel₀ hu (add_right_cancel eq))) e
  · exfalso
    apply h
    refine ⟨(q.1-p.1)/(p.2-q.2),?_⟩
    have he : (p.2:ℝ) - q.2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast e)
    push_cast
    field_simp
    linarith only [eq]

theorem vertical_lattice_of_labels (hd : det u v ≠ 0)
    (h : ∀ ρ : ℝ →ₗ[ℚ] ℝ, ρ u.1 + u.2 = 0 → ρ v.1 + v.2 = 0 →
      ρ 1 = 0 ∧ ρ alpha = 0) :
    ∃ t : ℝ, 0 < t ∧ (0,t) ∈ lattice u v := by
  suffices hh : ∃ t : ℝ, t ≠ 0 ∧ (0,t) ∈ lattice u v by
    obtain ⟨t,ht,hm⟩ := hh
    rcases ht.lt_or_gt with ht'|ht'
    · obtain ⟨m,n,he⟩ := hm
      exact ⟨-t,neg_pos.mpr ht',-m,-n,by
        rw [show ((0,-t):Plane) = -((0,t):Plane) by simp,he]; simp [add_comm]⟩
    · exact ⟨t,ht',hm⟩
  by_cases hu : u.1 = 0
  · exact ⟨u.2,fun e => hd (by simp [det,hu,e]),1,0,by simp [← hu]⟩
  obtain ⟨q,hq⟩ := dependence hu (projection_not_injective hd h)
  have hden : (q.den:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have ex : (q.den:ℝ)*v.1 = (q.num:ℝ)*u.1 := by
    rw [hq,Rat.cast_def]
    field_simp
  let t := (q.den:ℝ)*v.2 - (q.num:ℝ)*u.2
  have ht : t ≠ 0 := by
    intro he
    apply mul_ne_zero hden hd
    unfold det
    unfold t at he
    linear_combination u.1*he - u.2*ex
  refine ⟨t,ht,-q.num,(q.den:ℤ),?_⟩
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd] <;>
    simp only [zsmul_eq_mul,Int.cast_neg,Int.cast_natCast,t] <;> linarith only [ex]

theorem vertical_lattice (hc : Covers starTile Λ) (hd : det u v ≠ 0)
    (hu : Period Λ u) (hv : Period Λ v) :
    ∃ t : ℝ, 0 < t ∧ (0,t) ∈ lattice u v :=
  vertical_lattice_of_labels hd (graph_labels hc hd hu hv)

theorem vertical_of_full (hc : Covers starTile Λ) (hf : Full Λ) :
    ∃ t : ℝ, 0 < t ∧ Period Λ (0,t) := by
  obtain ⟨u,v,hd,hu,hv⟩ := hf
  obtain ⟨t,ht,m,n,e⟩ := vertical_lattice hc hd hu hv
  exact ⟨t,ht,e.symm ▸ (hu.int_mul m).add (hv.int_mul n)⟩

end PlanarTiling.Corner
