import PlanarTiling.AllOrders

/-! Differentiating a truncated exponential in a commutative algebra
removes just the last term of its exponential factor. -/
noncomputable section
namespace PlanarTiling.Flat
open Function Module Asymptotics Filter Topology
variable {δ : SeqR} {a b c : SeqC}
variable {A : Type} [CommRing A] [Algebra ℂ A] {X Y r : A} {D : Derivation ℂ A A}
    {s : ℕ → Plane} {E : Submodule ℂ A} {u : ℕ → E}
variable {θ : SeqR} {c₀ : ℕ → A}

def term (k : ℕ) (a : A) := ((k.factorial:ℂ)⁻¹) • a^k

def part (J : ℕ) (a : A) := ∑ k ∈ Finset.range (J+1), term k a

theorem part_zero (a : A) : part 0 a = 1 := by simp [part,term]

theorem part_step (J : ℕ) (a : A) : part (J+1) a = part J a + term (J+1) a :=
  Finset.sum_range_succ _ _

theorem term_diff (D : Derivation ℂ A A) (a : A) (k : ℕ) :
    D (term (k+1) a) = term k a * D a := by
  unfold term
  rw [Derivation.map_smul,Derivation.leibniz_pow,Nat.add_sub_cancel,
    ← Nat.cast_smul_eq_nsmul ℂ,smul_smul,smul_eq_mul,smul_mul_assoc,
    Nat.factorial_succ,Nat.cast_mul,mul_inv_rev, mul_assoc,inv_mul_cancel₀,mul_one]
  exact_mod_cast Nat.succ_ne_zero k

theorem part_diff (D : Derivation ℂ A A) (a : A) (J : ℕ) :
    D (part J a) = (part J a - term J a) * D a := by
  induction J with
  | zero => simp [part_zero,term]
  | succ J h =>
    rw [part_step,map_add,h,term_diff,add_sub_cancel_right,← add_mul,sub_add_cancel]

theorem ctrl_form (hs : s =O[L] θ) (X Y : A) : Ctrl θ (fun n => Form X Y (s n)) := by
  have h₁ : xCoord s =O[L] s := by
    apply IsBigO.of_bound 1
    exact Eventually.of_forall fun n => by
      simpa only [xCoord,Complex.norm_real,one_mul] using norm_fst_le (s n)
  have h₂ : yCoord s =O[L] s := by
    apply IsBigO.of_bound 1
    exact Eventually.of_forall fun n => by
      simpa only [yCoord,Complex.norm_real,one_mul] using norm_snd_le (s n)
  exact (single X (h₁.trans hs)).add (single Y (h₂.trans hs))

theorem Ctrl.term_bound (hb : Ctrl θ c₀) (k : ℕ) :
    Ctrl (θ^k) (fun n => term k (c₀ n)) :=
  (hb.pow k).scale _

theorem Ctrl.part_bound (hb : Ctrl θ c₀) (hd : Scale θ) (J : ℕ) :
    Ctrl 1 (fun n => part J (c₀ n)) :=
  sumCtrl (u := fun k n => term k (c₀ n)) _ fun k _ => (hb.term_bound k).bdd hd

theorem Ctrl.part_small (hb : Ctrl θ c₀) (hd : Scale θ) (J : ℕ) :
    Ctrl θ (fun n => part J (c₀ n) - 1) := by
  induction J with
  | zero => simp only [part_zero,sub_self]; exact null _ _
  | succ J h =>
    simp only [part_step,add_sub_right_comm]
    exact h.add ((hb.term_bound _).trans (by simpa using hd.weaken (Nat.succ_pos J)))

end PlanarTiling.Flat
