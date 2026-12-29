import PlanarTiling.TruncatedExponential

/-! Jet cancellation persists after differentiating at any chosen slot.
All products and error bounds take place in the algebra itself. -/
noncomputable section
namespace PlanarTiling.Flat
open Function Module Asymptotics Filter Topology
variable {δ : SeqR} {a b c : SeqC}
variable {A : Type} [CommRing A] [Algebra ℂ A] {X Y r : A} {D : Derivation ℂ A A}
    {s : ℕ → Plane} {E : Submodule ℂ A} {u : ℕ → E}
variable {θ : SeqR} {c₀ : ℕ → A}
variable {I : Type} {S : Finset I} {x : I → ℕ → Plane} {C : I → ℕ → A}

def Cancels (θ : SeqR) (X Y : A) (S : Finset I) (x : I → ℕ → Plane)
    (C : I → ℕ → A) : Prop :=
  ∀ J : ℕ, Ctrl (θ^(J+1)) (fun n => ∑ i ∈ S, C i n * part J (Form X Y (x i n)))

def revise (r X Y : A) (D : Derivation ℂ A A) (x : I → ℕ → Plane) (C : I → ℕ → A)
    (i j : I) (n : ℕ) := shifted r X Y D (x j n - x i n) (C j n)

theorem form_sub (X Y : A) (v w : Plane) :
    Form X Y (v-w) = Form X Y v - Form X Y w := by
  simp only [Form,Prod.fst_sub,Prod.snd_sub,Complex.ofReal_sub,sub_smul]
  abel

theorem shift_identity (r X Y : A) (D : Derivation ℂ A A) (J : ℕ) (v w : Plane) (a : A) :
    shifted r X Y D (v-w) a * part J (Form X Y v) =
      commutator r D (a * part J (Form X Y v)) -
      r * D (Form X Y w) * (a * part J (Form X Y v)) +
      r*a*(term J (Form X Y v) * D (Form X Y v)) := by
  have e (b : A) : commutator r D b = r * D b - D r * b := rfl
  rw [shifted,e,e,form_sub,map_sub,Derivation.leibniz,part_diff,smul_eq_mul,smul_eq_mul]
  ring

theorem Ctrl.constMul {p : SeqR} (h : Ctrl p c₀) (r : A) :
    Ctrl p (fun n => r * c₀ n) := h.map (LinearMap.mulLeft ℂ r)

theorem Ctrl.mulBound {p : SeqR} {b₀ : ℕ → A} (h : Ctrl p c₀) (hb : Ctrl 1 b₀) :
    Ctrl p (fun n => c₀ n * b₀ n) := by simpa only [mul_one] using h.mul hb

theorem Ctrl.boundMul {p : SeqR} {b₀ : ℕ → A} (h : Ctrl 1 c₀) (hb : Ctrl p b₀) :
    Ctrl p (fun n => c₀ n * b₀ n) := by simpa only [one_mul] using h.mul hb

theorem revise_bounded (hd : Scale θ) (r X Y : A) (D : Derivation ℂ A A)
    (hx : ∀ i ∈ S, x i =O[L] θ) (hc : ∀ i ∈ S, Ctrl 1 (C i))
    {i : I} (hi : i ∈ S) (j : I) (hj : j ∈ S) :
    Ctrl 1 (revise r X Y D x C i j) := by
  have hv := (ctrl_form ((hx j hj).sub (hx i hi)) X Y).trans hd.bdd
  exact ((hc j hj).map (commutator r D)).add
    (((hv.map D.toLinearMap).constMul r).boundMul (hc j hj))

theorem Cancels.revise_at (hz : Cancels θ X Y S x C) (hd : Scale θ) (r : A)
    (D : Derivation ℂ A A) (hx : ∀ i ∈ S, x i =O[L] θ)
    (hc : ∀ i ∈ S, Ctrl 1 (C i)) {i : I} (hi : i ∈ S) :
    Cancels θ X Y S x (revise r X Y D x C i) := by
  intro J
  have ha := (hz J).map (commutator r D)
  have hb := (((ctrl_form (hx i hi) X Y).trans hd.bdd).map D.toLinearMap).constMul r
  have he := sumCtrl (p := θ^(J+1)) (u := fun j n =>
    r*C j n*(term J (Form X Y (x j n)) * D (Form X Y (x j n)))) S (by
      intro j hj
      have ht := ctrl_form (hx j hj) X Y
      rw [pow_succ]
      exact ((hc j hj).constMul r).boundMul ((ht.term_bound J).mul (ht.map D.toLinearMap)))
  simp only [revise,shift_identity,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← map_sum]
  exact (ha.sub (hb.boundMul (hz J))).add he

end PlanarTiling.Flat
