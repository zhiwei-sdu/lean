import PlanarTiling.SlopeControl
import Mathlib.RingTheory.Derivation.Basic

/-! Derivations detect real directions. They need not detect every
complex direction, so the proportional case is included separately. -/
noncomputable section
namespace PlanarTiling.Flat
open Function Module Asymptotics Filter Topology
variable {δ : SeqR} {a b c : SeqC}
variable {A : Type} [CommRing A] [Algebra ℂ A] {X Y r : A} {D : Derivation ℂ A A}
    {s : ℕ → Plane} {E : Submodule ℂ A} {u : ℕ → E}

def Form (X Y : A) (v : Plane) := (v.1:ℂ) • X + (v.2:ℂ) • Y

def Detects (X Y : A) := ∀ v : Plane, v ≠ 0 → ∃ d : Derivation ℂ A A, d (Form X Y v) ≠ 0

theorem Detects.first (h : Detects X Y) : ∃ d : Derivation ℂ A A, d X ≠ 0 := by
  simpa [Form] using h (1,0) (by simp)

theorem Detects.nonreal (h : Detects X Y) {z : ℂ}
    (he : ∀ d : Derivation ℂ A A, d Y = z • d X) : z.im ≠ 0 := by
  intro hz
  have hz' : (z.re:ℂ) = z := by simpa [hz] using Complex.re_add_im z
  obtain ⟨d,hd⟩ := h (-z.re,1) (by simp)
  apply hd
  simp only [Form,map_add,map_neg,Derivation.map_smul,Complex.ofReal_neg,Complex.ofReal_one,neg_smul,
    one_smul,hz',he d,neg_add_cancel]

def times (E : Submodule ℂ A) (r : A) : E →ₗ[ℂ] A := (LinearMap.mulLeft ℂ r).comp E.subtype

theorem times_inj [IsDomain A] (E : Submodule ℂ A) (hr : r ≠ 0) : Injective (times E r) :=
  fun _ _ he => Subtype.ext (mul_left_cancel₀ hr he)

theorem times_sum (E : Submodule ℂ A) (r X Y : A) (z : ℂ) :
    times E (r*Y) + z • times E (r*X) = times E (r*(Y + z • X)) := by
  apply LinearMap.ext
  intro x
  change r*Y*x.val + z • (r*X*x.val) = r*(Y + z • X)*x.val
  simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc]

theorem times_scale (E : Submodule ℂ A) (r X : A) (z : ℂ) :
    times E (r*(z • X)) = z • times E (r*X) := by
  apply LinearMap.ext
  intro x
  change r*(z • X)*x.val = z • (r*X*x.val)
  rw [mul_smul_comm,smul_mul_assoc]

def commutator (r : A) (D : Derivation ℂ A A) : A →ₗ[ℂ] A :=
  (LinearMap.mulLeft ℂ r).comp D.toLinearMap - LinearMap.mulLeft ℂ (D r)

def shifted (r X Y : A) (D : Derivation ℂ A A) (v : Plane) (u : A) :=
  commutator r D u + r * D (Form X Y v) * u

theorem shifted_eq (r X Y : A) (D : Derivation ℂ A A) (v : Plane) (u : A) :
    shifted r X Y D v u = commutator r D u +
      (v.1:ℂ) • (r * D X * u) + (v.2:ℂ) • (r * D Y * u) := by
  simp only [shifted,Form,map_add,Derivation.map_smul,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,add_assoc]

theorem make_relation
    (he : ∀ f : A →ₗ[ℂ] ℂ, classOf δ (fun n => f (shifted r X Y D (s n) (u n))) = 0) :
    Relation δ (xCoord s) (yCoord s) u (times E (r * D X)) (times E (r * D Y))
      ((commutator r D).comp E.subtype) := by
  intro f
  simp only [shifted_eq] at he
  exact he f

end PlanarTiling.Flat
