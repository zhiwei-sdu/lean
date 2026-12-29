import PlanarTiling.LocalFilters

/-! Exact algebra of standard basis labels. A nonzero difference
of two such vectors determines the ordered pair uniquely. -/
noncomputable section
namespace PlanarTiling.Ray
open Function Set
variable {K : Type*} {v w a b c d : K → ℤ}

def ColorAt (v : K → ℤ) (k : K) : Prop :=
  v k = 1 ∧ ∀ j, j ≠ k → v j = 0

def Pure (v : K → ℤ) : Prop := ∃ k, ColorAt v k

theorem Pure.binary (h : Pure v) (i : K) : v i = 0 ∨ v i = 1 := by
  obtain ⟨k,hk,he⟩ := h
  by_cases hi : i = k
  · exact Or.inr (hi.symm ▸ hk)
  · exact Or.inl (he i hi)

theorem Pure.at_one (h : Pure v) {i : K} (hi : v i = 1) : ColorAt v i := by
  obtain ⟨k,hk⟩ := h
  have he : i = k := by
    by_contra hne
    exact one_ne_zero (hi.symm.trans (hk.2 i hne))
  exact he.symm ▸ hk

theorem ColorAt.eq {i : K} (h : ColorAt v i) (k : ColorAt w i) : v = w := by
  funext j
  by_cases hj : j = i
  · rw [hj,h.1,k.1]
  · rw [h.2 j hj,k.2 j hj]

theorem pure_intersection (hne : a ≠ b) (ha : Pure (a+c)) (hb : Pure (b+c))
    (hc : Pure (a+d)) (hd : Pure (b+d)) : c = d := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have h₁ := ha.binary i
  have h₂ := hb.binary i
  have h₃ := hc.binary i
  have h₄ := hd.binary i
  have hm : ((a+c) i = 1 ∧ (a+d) i = 1) ∨ ((b+c) i = 1 ∧ (b+d) i = 1) := by
    simp only [Pi.add_apply] at *
    omega
  rcases hm with h|h
  · exact add_left_cancel ((ha.at_one h.1).eq (hc.at_one h.2))
  · exact add_left_cancel ((hb.at_one h.1).eq (hd.at_one h.2))

theorem pure_pair (ha : Pure a) (hb : Pure b) (hc : Pure c) (hd : Pure d)
    (he : a+b = c+d) : a = c ∨ a = d := by
  obtain ⟨i,hi⟩ := ha
  have hs := congrFun he i
  rw [Pi.add_apply,Pi.add_apply,hi.1] at hs
  have hu := hb.binary i
  have hv := hc.binary i
  have hw := hd.binary i
  rcases (show c i = 1 ∨ d i = 1 by omega) with h|h
  · exact Or.inl (hi.eq (hc.at_one h))
  · exact Or.inr (hi.eq (hd.at_one h))

end PlanarTiling.Ray
