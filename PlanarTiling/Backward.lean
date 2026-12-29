import PlanarTiling.Differences

/-! A finite sum of travelling functions vanishing at every sufficiently
late time must already vanish at time zero. No bound on the functions
is used. This permits undoing a dilation after separating labels. -/
noncomputable section
namespace PlanarTiling.Shift
open Filter
variable {I G : Type*} [AddCommGroup G]

theorem travel_back (s : Finset I) (u : I → G) (g : I → G → ℤ)
    (h : ∀ᶠ n : ℕ in atTop, ∀ x, ∑ i ∈ s, g i (x+n • u i) = 0) :
    ∀ n : ℕ, ∀ x, ∑ i ∈ s, g i (x+n • u i) = 0 := by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert a s ha ih =>
    let P := fun (n : ℕ) x => ∑ i ∈ insert a s, g i (x+n • u i)
    let d := fun i y => g i (y+u i) - g i (y+u a)
    have diff (n : ℕ) (x : G) :
        P (n+1) x - P n (x+u a) = ∑ i ∈ s, d i (x+n • u i) := by
      unfold P d
      rw [Finset.sum_insert ha,Finset.sum_insert ha,Finset.sum_sub_distrib]
      simp only [succ_nsmul,← add_assoc,add_right_comm x (u a)]
      abel
    obtain ⟨K,hK⟩ := eventually_atTop.1 h
    have hd : ∀ᶠ n : ℕ in atTop, ∀ x, ∑ i ∈ s, d i (x+n • u i) = 0 := by
      filter_upwards [eventually_ge_atTop K] with n hn x
      rw [← diff]
      unfold P
      rw [hK _ (by omega),hK _ hn,sub_self]
    have he (n : ℕ) (x : G) : P (n+1) x = P n (x+u a) := by
      rw [← sub_eq_zero,diff,ih d hd]
    have eq (n k : ℕ) (x : G) : P (n+k) x = P n (x+k • u a) := by
      induction k generalizing x with
      | zero => simp
      | succ k hk =>
        rw [← Nat.add_assoc,he,hk,succ_nsmul,← add_assoc,add_right_comm]
    intro n x
    have hz : P (n+K) (x-K • u a) = 0 := hK (n+K) (by omega) _
    rwa [eq,sub_add_cancel] at hz

theorem undilate (s : Finset I) (w : I → ℤ) (v : I → G) (f : G → ℤ) (m : ℕ)
    (h : ∀ᶠ n : ℕ in atTop,
      act (mask ℤ s w (fun i => (1+n*m) • v i)) f = 0) :
    act (mask ℤ s w v) f = 0 := by
  let g := fun i y => w i * f (y+v i)
  let u := fun i => m • v i
  have hz : ∀ᶠ n : ℕ in atTop, ∀ x, ∑ i ∈ s, g i (x+n • u i) = 0 := by
    filter_upwards [h] with n hn x
    have hx := congrFun hn x
    simp only [mask_apply,Int.cast_id,Pi.zero_apply,add_smul,one_smul,mul_smul,
      ← add_assoc,add_right_comm x (v _)] at hx
    exact hx
  funext x
  simpa only [mask_apply,Int.cast_id,Pi.zero_apply,g,zero_smul,add_zero] using
    travel_back s u g hz 0 x

end PlanarTiling.Shift
