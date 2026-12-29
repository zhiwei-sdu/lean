import PlanarTiling.DominantCoordinate

/-! Divide all coefficients by one dominant scalar. The denominator
only needs to be nonzero eventually. -/
noncomputable section
namespace PlanarTiling.Flat
open Function Module Asymptotics Filter Topology
variable {δ : SeqR} {a b c : SeqC}
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {x y : ℕ → V} {p q : SeqR}
variable {I : Type} {S : Finset I} {u : I → ℕ → V} {θ : SeqR}

theorem inv_bound (a : SeqC) :
    ((fun n => ‖(a n)⁻¹‖) * (fun n => ‖a n‖)) =O[L] (1 : SeqR) := by
  apply IsBigO.of_bound 1
  refine Eventually.of_forall fun n => ?_
  rw [Pi.mul_apply,Pi.one_apply,norm_one,one_mul,← norm_mul,
    Real.norm_of_nonneg (norm_nonneg _)]
  by_cases ha : a n = 0
  · simp [ha]
  simp [ha]

theorem Ctrl.normalize (hx : Ctrl (fun n => ‖a n‖) x) :
    Ctrl 1 (fun n => (a n)⁻¹ • x n) :=
  (hx.smul (isBigO_refl (fun n => (a n)⁻¹) L).norm_right).trans (inv_bound a)

theorem inv_error (hb : b =O[L] (p*q)) (ha : q =O[L] a) :
    (fun n => (a n)⁻¹ * b n) =O[L] p := by
  have hq : (p*q) =O[L] (p * fun n => ‖a n‖) := (isBigO_refl p L).mul ha.norm_right
  have hh : ((fun n => ‖(a n)⁻¹‖) * (p * fun n => ‖a n‖)) =O[L] p := by
    rw [mul_left_comm]
    simpa only [mul_one] using (show
      (p * ((fun n => ‖(a n)⁻¹‖) * fun n => ‖a n‖)) =O[L] (p*1) from
      (isBigO_refl p L).mul (inv_bound a))
  exact ((isBigO_refl (fun n => (a n)⁻¹) L).norm_right.mul (hb.trans hq)).trans hh

theorem zero_if_normalized (hd : Scale θ) (hx : FlatAt θ (fun n => (a n)⁻¹ • x n))
    {f : V →ₗ[ℂ] ℂ} (he : ∀ n, f (x n) = a n) : ∀ᶠ n in L, a n = 0 := by
  have h := ((hx 1).scalar f)
  rw [pow_one] at h
  have ht := (h.trans_tendsto hd.1).norm.eventually_lt_const (by simp : ‖(0:ℂ)‖ < 1)
  filter_upwards [ht] with n hn
  by_contra hn'
  simp only [map_smul,he,smul_eq_mul,inv_mul_cancel₀ hn',norm_one,lt_self_iff_false] at hn

theorem uniform_control (hs : S.Nonempty) (hu : ∀ i ∈ S, Ctrl 1 (u i)) (hd : Scale θ)
    (h : ∀ a : SeqC, q =O[L] a → (∀ i ∈ S, Ctrl 1 (fun n => (a n)⁻¹ • u i n)) →
      ∀ i ∈ S, FlatAt θ (fun n => (a n)⁻¹ • u i n)) :
    ∀ i ∈ S, Ctrl q (u i) := by
  obtain ⟨i,hi,f,hf⟩ := dominant_scalar hs hu
  let b := fun n => f (u i n)
  have hb : b =O[L] q := by
    rcases total_order b q with he|he
    · exact he
    have hz := zero_if_normalized hd (h b he (fun j hj => (hf j hj).normalize) i hi)
      (f := f) (fun _ => rfl)
    exact (isBigO_zero _ _).congr' (EventuallyEq.symm hz) EventuallyEq.rfl
  exact fun j hj => (hf j hj).trans hb.norm_left

end PlanarTiling.Flat
