import PlanarTiling.SeparateConfig
import PlanarTiling.Targets
import PlanarTiling.Weights

/-! Moving an identity on a complement through the covering equation.
A finite annihilator of a complement has total coefficient zero. -/
noncomputable section
namespace PlanarTiling.Shift
open Function Set MeasureTheory Filter
open scoped Pointwise
variable {Ω Λ : Region}

theorem translated_finite (hl : LocFinite Λ) (a : Plane) :
    LocFinite (support (move (lamp Λ) a)) := by
  have he : support (move (lamp Λ) a) ⊆ Λ + {(-a)} := by
    intro x hx
    have hm : x+a ∈ support (lamp Λ) := hx
    rw [lamp_support] at hm
    exact ⟨x+a,hm,-a,rfl,add_neg_cancel_right x a⟩
  exact (hl.add_finite (finite_singleton _)).mono he

theorem complement_mass {I : Type*} (ha : Admissible Ω) (hc : Covers Ω Λ)
    (s : Finset I) (w : I → ℤ) (v : I → Plane)
    (h : ∀ x, ∑ i ∈ s, w i * lamp Λ (x+v i) = 0) : ∑ i ∈ s, w i = 0 := by
  have he : ∀ᵐ x ∂volume, ∀ i ∈ s, conv (lamp Ω) (move (lamp Λ) (v i)) x = 1 := by
    refine s.finite_toSet.eventually_all.mpr fun i _ => ?_
    exact Solves.moved (G := 1) (conv_one hc) (L := ⊤) (fun _ _ _ => rfl) (by simp)
  obtain ⟨x,hx⟩ := he.exists
  let F := fun a i => w i * (lamp Λ (a+v i) * lamp Ω (x-a))
  have hf (i : I) (_ : i ∈ s) : (support (fun a => F a i)).Finite := by
    have hl := translated_finite (hc.locFinite ha) (v i)
    have hb : Bornology.IsBounded (support (lamp Ω)) := by rw [lamp_support]; exact ha.1
    exact (conv_finite hb hl x).subset fun _ hh => right_ne_zero_of_mul hh
  have hz : (∑ᶠ a, ∑ i ∈ s, F a i) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro a
    simp only [F,← mul_assoc,← Finset.sum_mul,h,zero_mul]
  rw [finsum_sum_comm s F hf] at hz
  apply Eq.trans _ hz
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold F
  rw [← mul_finsum]
  change w i = w i * conv (lamp Ω) (move (lamp Λ) (v i)) x
  rw [hx i hi,mul_one]

end PlanarTiling.Shift
