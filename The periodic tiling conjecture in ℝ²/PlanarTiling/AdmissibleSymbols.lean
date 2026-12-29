import PlanarTiling.PolynomialIdentity
import PlanarTiling.DirectionalProduct

/-! The coordinate variables act by transposed differentiation of
tests. The minus sign below converts these to distributional derivatives. -/
noncomputable section
namespace PlanarTiling.Distribution
open Function Coordinates
variable {U : Region} {b : Plane} {T : Dual U}
    {I : Type} [Fintype I] {F : I → Dual U} {h : ℕ → I → Plane}
attribute [local instance] actionModule action_tower

def symbol (p : Factor) : R := -Flat.Form x₁ x₂ p.1 - algebraMap ℂ R p.2

def symbols : List Factor → R
  | [] => 1
  | p :: l => symbol p * symbols l

theorem symbols_append (l k : List Factor) : symbols (l ++ k) = symbols l * symbols k := by
  induction l with
  | nil => simp [symbols]
  | cons p l ih => rw [List.cons_append,symbols,symbols,ih,mul_assoc]

def allowed : Submonoid R where
  carrier := {q | ∃ l, AdmissibleList l ∧ symbols l = q}
  one_mem' := ⟨[],by simp [AdmissibleList],rfl⟩
  mul_mem' := by
    rintro _ _ ⟨l,hl,rfl⟩ ⟨k,hk,rfl⟩
    exact ⟨l ++ k,fun p hp => (List.mem_append.mp hp).elim (hl p) (hk p),symbols_append _ _⟩

theorem symbol_mem (hb : b ≠ 0) (z : ℂ) : symbol (b,z) ∈ allowed := by
  refine ⟨[(b,z)],?_,by rw [symbols,symbols,mul_one]⟩
  intro p hp
  rw [List.mem_singleton.mp hp]
  exact hb

theorem symbol_smul (p : Factor) (T : Dual U) :
    symbol p • T = firstOrder U p T := by
  rw [symbol,sub_smul,neg_smul,action_form,action_const]
  rfl

theorem symbols_smul (l : List Factor) (T : Dual U) : symbols l • T = productD U l T := by
  induction l with
  | nil => rw [symbols,productD,one_smul,Module.End.one_apply]
  | cons p l ih => rw [symbols,productD,mul_smul,ih,symbol_smul,Module.End.mul_apply]

theorem symbol_detect {A : Type} [CommRing A] [Algebra ℂ A] (π : R →ₐ[ℂ] A)
    (b : Plane) (z : ℂ) (he : Flat.Form (π x₁) (π x₂) b = algebraMap ℂ A z) :
    π (symbol (b,-z)) = 0 := by
  simp only [symbol,map_sub,map_neg,Flat.Form,map_add,map_smul,AlgHom.commutes]
  unfold Flat.Form at he
  rw [he,sub_self]

end PlanarTiling.Distribution
