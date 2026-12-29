import PlanarTiling.DistributionModel

/-! Testing on a common moving translate. An estimate for each fixed
vector gives the corresponding estimate on controlled coefficients. -/
noncomputable section
namespace PlanarTiling.Distribution
open Function Asymptotics Filter Topology Flat
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {U : Region} {v w : ℕ → Plane} {f : Scalar} {δ θ p q : SeqR}
    {I : Type} {S : Finset I} {x : I → ℕ → Plane} {C : I → ℕ → V} {u : ℕ → V}
variable {A : Type} [CommRing A] [Algebra ℂ A] {X Y : A}

theorem family_bound (z : ℕ → V →ₗ[ℂ] ℂ) (hz : ∀ a, (fun n => z n a) =O[L] p)
    (hu : Ctrl q u) : (fun n => z n (u n)) =O[L] (q*p) := by
  apply inductionCtrl (P := fun y => (fun n => z n (y n)) =O[L] (q*p)) hu
  · intro a t ha
    simp only [map_smul,smul_eq_mul]
    exact ha.mul (hz t)
  · simp only [Pi.zero_apply,map_zero]
    exact isBigO_zero _ _
  · intro y l hy hl
    simp only [Pi.add_apply,map_add]
    exact hy.add hl
  intro a t h
  simp only [Pi.smul_apply,map_smul,smul_eq_mul]
  exact h.const_mul_left a

variable (M : Model U V)

def Model.observe (b : Plane) (f : Scalar) : V →ₗ[ℂ] ℂ where
  toFun a := pair (M.val a) (trans b f)
  map_add' a c := by
    rw [map_add]
    by_cases h : trans b f ∈ tests U
    · rw [pair_eq _ h,pair_eq _ h,pair_eq _ h]; rfl
    simp [pair,h]
  map_smul' z a := by
    rw [map_smul,RingHom.id_apply]
    by_cases h : trans b f ∈ tests U
    · rw [pair_eq _ h,pair_eq _ h]; rfl
    simp [pair,h]

theorem Model.observe_zero (hf : f ∈ tests U) (a : V) :
    M.observe 0 f a = M.val a ⟨f,hf⟩ := by
  change pair (M.val a) (trans 0 f) = _
  rw [trans_zero,pair_eq _ hf]

theorem Model.observe_bound (ho : IsOpen U) (hf : f ∈ tests U) (hv : Tendsto v L (𝓝 0))
    (hu : Ctrl q u) : (fun n => M.observe (v n) f (u n)) =O[L] q := by
  have hh (a : V) : (fun n => M.observe (v n) f a) =O[L] (1 : SeqR) := by
    have ht := ((pair_continuous ho (M.regular a) hf).tendsto.comp hv).norm
    apply IsBigO.of_bound (‖pair (M.val a) (trans 0 f)‖+1)
    filter_upwards [ht.eventually_lt_const (lt_add_one _)] with n hn
    rw [Pi.one_apply,norm_one,mul_one]
    exact hn.le
  simpa only [mul_one] using family_bound (fun n => M.observe (v n) f) hh hu

theorem Model.observe_taylor (ho : IsOpen U) (hf : f ∈ tests U) (hv : Tendsto v L (𝓝 0))
    (hw : Tendsto w L (𝓝 0)) (hu : Ctrl 1 u) (J : ℕ) :
    (fun n => M.observe (w n + v n) f (u n) -
      M.observe (w n) f (M.jet J (v n) (u n))) =O[L] (mag v ^ (J+1)) := by
  let z := fun n => M.observe (w n + v n) f - (M.observe (w n) f).comp (M.jet J (v n))
  have hh (a : V) : (fun n => z n a) =O[L] (mag v ^ (J+1)) := by
    obtain ⟨B,r,_,hr,h⟩ := pair_taylor ho (M.regular a) hf J
    apply IsBigO.of_bound B
    filter_upwards [(hw.norm.add hv.norm).eventually_lt_const (by simpa using hr :
      ‖(0:Plane)‖ + ‖(0:Plane)‖ < r)] with n hn
    change ‖pair (M.val a) (trans (w n + v n) f) -
      pair (M.val (M.jet J (v n) a)) (trans (w n) f)‖ ≤ B * ‖‖v n‖^(J+1)‖
    rw [M.jet_eq,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact h _ _ hn
  have e := family_bound z hh hu
  rw [one_mul] at e
  exact e

end PlanarTiling.Distribution
