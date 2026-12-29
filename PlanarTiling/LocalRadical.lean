import PlanarTiling.LocalSeparation

/-! Bounded integer values remove repeated directions on a smaller
ball. An arithmetic progression with a nonzero integral common
difference cannot remain bounded for sufficiently many steps. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Metric MeasureTheory Filter

variable {I G : Type*} [NormedAddCommGroup G] {B : ℕ} {f : G → ℤ}

theorem cube_bound (hb : ∀ x, (f x).natAbs ≤ B) (s : Finset I) (v : I → G) (x : G) :
    (act (differences s v) f x).natAbs ≤ 2^s.card * B := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simpa [differences] using hb x
  | insert i s hi ih =>
    rw [apply_insert hi,delta_apply,Finset.card_insert_of_notMem hi,pow_succ,mul_right_comm]
    have h₁ := ih x
    have h₂ := ih (x+v i)
    omega

variable [MeasurableSpace G] [NormedSpace ℝ G] {μ : Measure G} {p v : G} {r R : ℝ}

theorem ZeroBall.affine (h : ZeroBall μ p R (act (delta v) (act (delta v) f)))
    (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ) (n : ℕ) :
    ∀ᵐ x ∂μ, dist x p + n*‖v‖ < R →
      f x - f (x+n • v) = (n:ℤ) * act (delta v) f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    filter_upwards [ih,h.walk tr (n:ℤ)] with x hx he hz
    rw [natCast_zsmul] at he
    rw [Nat.cast_succ,add_mul,one_mul] at hz
    have hd : dist x p + n*‖v‖ < R := by linarith [norm_nonneg v]
    have hg := he ((add_le_add_left norm_nsmul_le _).trans_lt hd)
    have hj := hx hd
    rw [succ_nsmul,← add_assoc,Nat.cast_succ,add_mul,one_mul]
    rw [hg,delta_apply] at hj ⊢
    omega

theorem ZeroBall.once (h : ZeroBall μ p R (act (delta v) (act (delta v) f)))
    (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ)
    (hb : ∀ x, (f x).natAbs ≤ B) {n : ℕ} (hn : B+B < n) (hr : r + n*‖v‖ ≤ R) :
    ZeroBall μ p r (act (delta v) f) := by
  filter_upwards [h.affine tr n] with x hx hxr
  have he := hx ((add_lt_add_right (mem_ball.mp hxr) _).trans_le hr)
  by_contra hz
  have hu : n ≤ (f x - f (x+n • v)).natAbs := by
    rw [he,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hz)
  have := hb x
  have := hb (x+n • v)
  omega

end PlanarTiling.Shift
