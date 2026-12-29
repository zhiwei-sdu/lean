import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Finite-label form of the algebra behind Lemma 3.1.
This works in any commutative ring in which square-zero elements vanish.
It does not construct the character transforms or their inverse. -/

namespace PlanarTiling.Separation

variable {R : Type*} [CommRing R]

def Balanced (s t : Finset ℝ) (A B : ℝ → R) : Prop :=
  ∀ z : ℝ, ∑ p ∈ s ×ˢ t,
    (if p.1 + p.2 = z then A p.1 * B p.2 else 0) = 0

/-- Multiplying a minimal nonzero coefficient by its own identity kills
the off-diagonal terms. The remaining square must then be zero. -/
theorem pair_zero (square : ∀ a : R, a * a = 0 → a = 0)
    {s t : Finset ℝ} {A B : ℝ → R} (h : Balanced s t A B)
    (x : ℝ) (hx : x ∈ s) (y : ℝ) (hy : y ∈ t) : A x * B y = 0 := by
  classical
  by_contra hxy
  let support := (s ×ˢ t).filter (fun p => A p.1 * B p.2 ≠ 0)
  have hn : support.Nonempty :=
    ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩⟩
  obtain ⟨⟨u,v⟩,hm,hmin⟩ := Finset.exists_min_image support (fun p => p.1+p.2) hn
  obtain ⟨huv,hnz⟩ := Finset.mem_filter.mp hm
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
  have earlier : ∀ i ∈ s, ∀ j ∈ t, i+j < u+v → A i * B j = 0 := by
    intro i hi j hj hlt
    by_contra hc
    exact (not_le_of_gt hlt) (hmin (i,j)
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hc⟩))
  have he := congrArg (fun a => (A u * B v) * a) (h (u+v))
  simp only [Finset.mul_sum, mul_zero] at he
  rw [Finset.sum_eq_single (u,v)] at he
  · simp only [if_true] at he
    exact hnz (square _ he)
  · rintro ⟨i,j⟩ hij hne
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    change A u * B v * (if i+j = u+v then A i * B j else 0) = 0
    split
    · rename_i eq
      rw [show A u * B v * (A i * B j) = A i * B v * (A u * B j) by ac_rfl]
      rcases lt_trichotomy i u with hlt | heq | hgt
      · rw [earlier i hi v hv (by linarith), zero_mul]
      · exact False.elim (hne (Prod.ext heq (show j = v by linarith)))
      · rw [earlier u hu j hj (by linarith), mul_zero]
    · exact mul_zero _
  · exact fun ne => False.elim (ne huv)

/-- At each frequency, a separated label of B still annihilates the
whole first factor. -/
theorem fiber_zero (square : ∀ a : R, a * a = 0 → a = 0)
    {s t : Finset ℝ} {A B : ℝ → R} (h : Balanced s t A B)
    (y : ℝ) (hy : y ∈ t) : (∑ x ∈ s, A x) * B y = 0 := by
  rw [Finset.sum_mul]
  exact Finset.sum_eq_zero fun x hx => pair_zero square h x hx y hy

theorem scalar_zero {K : Type*} [Field K]
    {s t : Finset ℝ} {A B : ℝ → K} (h : Balanced s t A B)
    (ha : ∑ x ∈ s, A x ≠ 0) (y : ℝ) (hy : y ∈ t) : B y = 0 := by
  have hs : ∀ a : K, a * a = 0 → a = 0 := by
    intro a e
    exact (mul_eq_zero.mp e).elim id id
  exact (mul_eq_zero.mp (fiber_zero hs h y hy)).resolve_left ha

end PlanarTiling.Separation
