import PlanarTiling.FlatQuotient

/-! A small multiplier whose magnitude dominates the scale has no
eigenvectors modulo flat sequences. -/
noncomputable section
namespace PlanarTiling.Flat
open Function Module Asymptotics Filter Topology
variable {δ : SeqR} {a b c : SeqC}

def Scale (δ : SeqR) := Tendsto δ L (𝓝 0) ∧ ∀ᶠ n in L, 0 < δ n

theorem cancel (hd : Scale δ) (ha : δ =O[L] a) (he : classOf δ (a*c) = 0) :
    classOf δ c = 0 := by
  obtain ⟨B,hB,h⟩ := ha.exists_pos
  apply zero_class.mpr
  intro k
  obtain ⟨C,hC⟩ := (zero_class.mp he (k+1)).bound
  apply IsBigO.of_bound (B*C)
  filter_upwards [h.bound,hC,hd.2] with n hn hh hp
  simp only [Pi.mul_apply,norm_mul,pow_succ,norm_pow] at hh
  rw [norm_pow]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hp.ne')
  calc
    ‖δ n‖ * ‖c n‖ ≤ (B*‖a n‖) * ‖c n‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
    _ = B * (‖a n‖ * ‖c n‖) := mul_assoc _ _ _
    _ ≤ B * (C * (‖δ n‖^k * ‖δ n‖)) := mul_le_mul_of_nonneg_left hh hB.le
    _ = _ := by ring

theorem away (hd : Scale δ) {z : ℂ} (hz : z ≠ 0) (ha : Tendsto a L (𝓝 z)) :
    δ =O[L] a := by
  apply IsBigO.of_bound 1
  have h := (hd.1.norm.eventually_lt ha.norm (by
    rw [norm_zero]; exact norm_pos_iff.mpr hz))
  exact h.mono fun n hn => by rw [one_mul]; exact hn.le

theorem no_eigen (hd : Scale δ) (ha : Tiny a) (ho : δ =O[L] a)
    {z : ℂ} {u : Q δ} (he : mult δ ha u = z • u) : u = 0 := by
  obtain ⟨c,rfl⟩ := (errors δ).mkQ_surjective u
  have hx : δ =O[L] (a - fun _ => z) := by
    by_cases hz : z = 0
    · subst z
      change δ =O[L] (a - (0 : SeqC))
      rwa [sub_zero]
    apply away hd (neg_ne_zero.mpr hz)
    simpa only [zero_sub] using ha.sub (tendsto_const_nhds (x := z))
  apply cancel (c := c) hd hx
  change classOf δ (a*c) = z • classOf δ c at he
  rw [sub_mul,show (fun _ : ℕ => z)*c = z • c from rfl,map_sub,map_smul,he,sub_self]

theorem stable_zero (hd : Scale δ) (ha : Tiny a) (ho : δ =O[L] a)
    {M : Submodule ℂ (Q δ)} [FiniteDimensional ℂ M]
    (hm : Pencil.Stable (mult δ ha) M) : M = ⊥ := by
  by_contra hn
  haveI : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hn
  let X : Module.End ℂ M := (mult δ ha).restrict hm
  obtain ⟨z,hz⟩ := X.exists_eigenvalue
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  have he : mult δ ha v.val = z • v.val := congrArg Subtype.val hv.apply_eq_smul
  exact hv.2 (Subtype.ext (no_eigen hd ha ho he))

end PlanarTiling.Flat
