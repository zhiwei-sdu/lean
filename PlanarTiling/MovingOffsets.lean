import PlanarTiling.CommonRelation

/-! After passage to limits, collisions of any two error terms can
occur at most once for arithmetically separated starting offsets. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory
open scoped Pointwise
variable {I : Type} [Fintype I] {K : Type} [Field K]
variable {R : Subalgebra ℤ ℂ} {F : ℝ → ℂ} {b : I → ℝ} {a : I → ℂ}
    {h : ℝ} {z c : ℂ} {i : I}
open Cycle
variable {p : ℕ}

def Apart (b : I → ℝ) (h : ℝ) := ∀ j k, j ≠ k → ∀ q : ℚ, b j - b k ≠ (q:ℝ)*h

omit [Fintype I] in
theorem Apart.neg (ha : Apart b h) : Apart (fun j => -b j) h := by
  intro j k hj q he
  exact ha k j (Ne.symm hj) q (by linarith)

omit [Fintype I] in
theorem slide_difference (ha : Apart b h) (hp : p.Prime) {j k : I} (hne : j ≠ k) :
    Injective (fun n => slide h p n b j - slide h p n b k) := by
  intro m n he
  by_contra hmn
  have h0 : ((p^m:ℕ):ℝ) - (p^n:ℕ) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne ((Nat.pow_right_injective hp.two_le).ne hmn))
  let d (s : ℕ) := ⌊((p^s) • b j)/h⌋ - ⌊((p^s) • b k)/h⌋
  apply ha j k hne (((d m:ℚ)-d n)/(((p^m:ℕ):ℚ)-(p^n:ℕ)))
  rw [Rat.cast_div,Rat.cast_sub,Rat.cast_sub,Rat.cast_natCast,Rat.cast_natCast,
    Rat.cast_intCast,Rat.cast_intCast,div_mul_eq_mul_div,eq_div_iff h0]
  simp only [slide,wrap,nsmul_eq_mul] at he
  simp only [d,Int.cast_sub,nsmul_eq_mul]
  linarith

theorem avoid_collision {f : ℕ → ℝ} (hf : Injective f) (x : ℝ) :
    ∀ᶠ n in (tailU : Filter ℕ), f n ≠ x := by
  by_cases hx : ∃ n, f n = x
  · obtain ⟨k,rfl⟩ := hx
    exact ((eventually_gt_atTop k).filter_mono tailU_le).mono fun _ ht => hf.ne ht.ne'
  exact Eventually.of_forall (not_exists.mp hx)

theorem offset_limits (hh : 0 < h) (ha : Apart b h) (hp : p.Prime) :
    ∃ L : I → ℝ, (∀ j, L j ∈ Icc 0 h) ∧
      (∀ j, Tendsto (fun k => slide h p k b j - L j) (tailU : Filter ℕ) (𝓝 0)) ∧
      ∀ᶠ k in (tailU : Filter ℕ), Injective (fun j => slide h p k b j - L j) := by
  choose L hL hl using fun j => compact_limit (isCompact_Icc (a := 0) (b := h))
    tailU (fun k => slide h p k b j) (Eventually.of_forall fun k =>
      Ico_subset_Icc_self (wrap_in hh _))
  refine ⟨L,hL,fun j => ?_,?_⟩
  · simpa only [sub_self] using (hl j).sub (tendsto_const_nhds (x := L j))
  have hen (j k : I) : ∀ᶠ n in (tailU : Filter ℕ), slide h p n b j - L j =
      slide h p n b k - L k → j = k := by
    by_cases e : j = k
    · exact Eventually.of_forall fun _ _ => e
    filter_upwards [avoid_collision (slide_difference ha hp e) (L j - L k)] with n hn eq
    exact (hn (by linarith)).elim
  filter_upwards [eventually_all.mpr fun j => eventually_all.mpr (hen j)] with n hn
  exact fun {_ _} => hn _ _

end PlanarTiling.Frequency
