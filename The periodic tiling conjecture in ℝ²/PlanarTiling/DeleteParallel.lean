import PlanarTiling.LocalRadical

/-! A common smaller radius suffices for all colours when two
directions of the mixed difference are parallel. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Filter Function MeasureTheory
variable {G I K : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [NormedSpace ℝ G]
    {μ : Measure G} {p : G} {r R : ℝ} {s : Finset I} {u : I → G} {F : K → G → ℤ}

theorem MixedZero.shrink {f : G → ℤ} (h : MixedZero μ p R s u f) (hr : r ≤ R) :
    MixedZero μ p r s u f :=
  fun a ha => (h a (ha.trans_le hr)).mono hr

variable [DecidableEq I]

theorem delete_parallel (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ)
    {B : ℕ} (hb : ∀ k x, (F k x).natAbs ≤ B)
    {i j : I} (hi : i ∉ s) (hj : j ∉ insert i s)
    {c : ℝ} (he : c • u j = u i) (hR : 0 < R)
    (h : ∀ k, MixedZero μ p R (insert j (insert i s)) u (F k)) :
    ∃ r : ℝ, 0 < r ∧ ∀ k, MixedZero μ p r (insert i s) u (F k) := by
  let C := 2^s.card * B
  let n := C + C + 1
  let r := R / ((n:ℝ)+2)
  have hr : 0 < r := by unfold r; positivity
  have hn : r*((n:ℝ)+2) = R := div_mul_cancel₀ _ (by positivity)
  refine ⟨r,hr,?_⟩
  intro k a ha
  let w := fun l => a l • u l
  let b := update a j (a i * c)
  let v := fun l => b l • u l
  have hv (l) (hl : l ∈ insert i s) : v l = w l := by
    have hne : l ≠ j := fun e => hj (e ▸ hl)
    simp only [v,w,b,update_of_ne hne]
  have hvj : v j = w i := by simp only [v,b,w,update_self,mul_smul,he]
  have hw : ‖w i‖ < r :=
    lt_of_le_of_lt (Finset.single_le_sum (f := fun l => ‖w l‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_insert_self i s)) ha
  have hz : r*2 ≤ R := by nlinarith [show 0 ≤ (n:ℝ) from Nat.cast_nonneg n]
  have hh : ∑ l ∈ insert j (insert i s), ‖v l‖ < R := by
    rw [Finset.sum_insert hj,hvj,Finset.sum_congr rfl
      (show ∀ l ∈ insert i s, ‖v l‖ = ‖w l‖ from fun l hl => congrArg norm (hv l hl))]
    exact (add_lt_add hw ha).trans_le (by linarith)
  have hd : differences (insert i s) v = differences (insert i s) w :=
    Finset.prod_congr rfl fun l hl => congrArg delta (hv l hl)
  have heq : ZeroBall μ p R (act (differences (insert j (insert i s)) v) (F k)) :=
    h k b hh
  rw [apply_insert hj,hd,hvj,apply_insert hi] at heq
  change ZeroBall μ p r (act (differences (insert i s) w) (F k))
  rw [apply_insert hi]
  apply heq.once tr (cube_bound (hb k) s w) (show C+C < n from Nat.lt_succ_self _)
  nlinarith [show 0 ≤ (n:ℝ) from Nat.cast_nonneg n]

end PlanarTiling.Shift
