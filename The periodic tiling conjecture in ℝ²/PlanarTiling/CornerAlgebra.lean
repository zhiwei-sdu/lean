import PlanarTiling.Separation
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Finite atomic version of Lemma 3.1, valid on an arbitrary abelian
group, torsion allowed. No topology on the labeling map is needed. -/
noncomputable section
namespace PlanarTiling.Corner
variable {G : Type*} [AddCommGroup G]
abbrev GR (G : Type*) [AddCommGroup G] := AddMonoidAlgebra ℤ G

theorem square_zero (a : GR G) (ha : a*a=0) : a=0 := by
  classical
  let e : G ≃+ G := {
    toFun := fun g => -g
    invFun := fun g => -g
    left_inv := neg_neg
    right_inv := neg_neg
    map_add' := by intros; abel }
  let rev := AddMonoidAlgebra.domCongr ℤ ℤ e
  have ev (x : GR G) (g : G) : rev x g = x (-g) := rfl
  have core (x : GR G) (hx : x * rev x = 0) : x = 0 := by
    have hc : (x * rev x) 0 = 0 := by rw [hx]; rfl
    rw [AddMonoidAlgebra.mul_apply_left] at hc
    change (∑ g ∈ x.support, x g * rev x (-g+0)) = 0 at hc
    simp only [add_zero,ev,neg_neg] at hc
    apply AddMonoidAlgebra.ext
    intro i
    change x i = 0
    by_contra hi
    have hs := Finset.single_le_sum (f := fun g => x g*x g)
      (fun g _ => mul_self_nonneg _) (Finsupp.mem_support_iff.mpr hi)
    rw [hc] at hs
    exact hi (mul_self_eq_zero.mp (le_antisymm hs (mul_self_nonneg _)))
  have hrev : rev (rev a) = a := by
    apply AddMonoidAlgebra.ext
    intro i
    change a (- -i) = a i
    rw [neg_neg]
  apply core
  apply core
  rw [map_mul,hrev,show (a*rev a)*(rev a*a) = (a*a)*(rev a*rev a) by ac_rfl,ha,zero_mul]

def part (f : G →+ ℝ) (a : GR G) (x : ℝ) : GR G :=
  Finsupp.filter (fun g => f g = x) a

theorem part_at (f : G →+ ℝ) (a : GR G) (x : ℝ) (g : G) :
    part f a x g = if f g = x then a g else 0 := rfl

theorem at_sum {ι : Type*} (s : Finset ι) (u : ι → GR G) (g : G) :
    (∑ i ∈ s, u i) g = ∑ i ∈ s, u i g := Finsupp.finset_sum_apply _ _ _

theorem sum_part (f : G →+ ℝ) (a : GR G) :
    ∑ x ∈ a.support.image f, part f a x = a := by
  classical
  apply AddMonoidAlgebra.ext
  intro g
  rw [at_sum]
  by_cases h : a g = 0
  · simp [part_at,h]
  · rw [Finset.sum_eq_single_of_mem (f g)
        (Finset.mem_image_of_mem f (Finsupp.mem_support_iff.mpr h))]
    · simp [part_at]
    · intro i _ hi
      rw [part_at,if_neg (Ne.symm hi)]

theorem off (f : G →+ ℝ) (a b : GR G) (x y : ℝ) (g : G) (h : x+y ≠ f g) :
    (part f a x * part f b y) g = 0 := by
  classical
  rw [AddMonoidAlgebra.mul_apply_left]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro u _
  change part f a x u * part f b y (-u+g) = 0
  by_cases hu : f u = x
  · have hv : f (-u + g) ≠ y := by
      rw [map_add,map_neg,hu]
      intro he
      exact h (by linarith)
    rw [part_at f b,if_neg hv,mul_zero]
  · rw [part_at f a,if_neg hu,zero_mul]

theorem separate (f : G →+ ℝ) {a b : GR G} (hab : a*b=0) (z : ℝ) :
    a * part f b z = 0 := by
  classical
  let s := a.support.image f
  let t := b.support.image f
  have total : (∑ p ∈ s ×ˢ t, part f a p.1 * part f b p.2) = 0 := by
    rw [Finset.sum_product]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    unfold s t
    rw [sum_part,sum_part,hab]
  have hh : Separation.Balanced s t (part f a) (part f b) := by
    intro w
    apply AddMonoidAlgebra.ext
    intro g
    rw [at_sum]
    change (∑ p ∈ s ×ˢ t, (if p.1+p.2=w then part f a p.1 * part f b p.2 else 0) g) = (0:ℤ)
    by_cases hw : f g = w
    · have he := congrArg (fun q : GR G => q g) total
      dsimp only at he
      rw [at_sum] at he
      refine Eq.trans ?_ he
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p.1 + p.2 = w
      · rw [if_pos hp]
      · rw [if_neg hp,off f a b _ _ g (by rw [hw]; exact hp)]
        rfl
    · apply Finset.sum_eq_zero
      intro p _
      by_cases hp : p.1 + p.2 = w
      · rw [if_pos hp,off f a b _ _ g (by rw [hp]; exact Ne.symm hw)]
      · rw [if_neg hp]; rfl
  by_cases hz : z ∈ t
  · have h := Separation.fiber_zero square_zero hh z hz
    rw [show (∑ x ∈ s, part f a x) = a from sum_part f a] at h
    exact h
  · have h : part f b z = 0 := by
      apply AddMonoidAlgebra.ext
      intro g
      rw [part_at]
      split
      · rename_i he
        change b g = 0
        by_contra hne
        exact hz (Finset.mem_image.mpr ⟨g,Finsupp.mem_support_iff.mpr hne,he⟩)
      · rfl
    rw [h,mul_zero]

end PlanarTiling.Corner
