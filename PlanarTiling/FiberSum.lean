import PlanarTiling.OrbitKernel

/-! Group a finitely supported sum by height. No enumeration
of all real heights and no analytic summability theorem is needed. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function

def fiberSum {R : Type*} [AddCommMonoid R] (h : Plane →+ ℝ) (t : ℝ)
    (w : Plane → R) : R := ∑ᶠ a, if h a = t then w a else 0

variable {R : Type*} [AddCommMonoid R] {h : Plane →+ ℝ} {t : ℝ} {w : Plane → R}

theorem fiberSum_restrict {s : Finset Plane} (hs : support w ⊆ ↑s) :
    fiberSum h t w = ∑ a ∈ s, if h a = t then w a else 0 := by
  apply finsum_eq_sum_of_support_subset
  intro x hx
  exact hs (show w x ≠ 0 from fun he => hx (by simp only [he,ite_self]))

theorem fiberSum_total (h : Plane →+ ℝ) (hw : (support w).Finite) :
    ∑ᶠ t, fiberSum h t w = ∑ᶠ a, w a := by
  have hs : support w ⊆ (hw.toFinset : Region) := fun _ ha => hw.mem_toFinset.mpr ha
  have he (a : Plane) (_ : a ∈ hw.toFinset) :
      (support fun t => if h a = t then w a else 0).Finite := by
    apply (finite_singleton (h a)).subset
    intro t ht
    by_contra hn
    exact ht (if_neg (Ne.symm hn))
  simp only [fiberSum_restrict hs]
  rw [finsum_sum_comm _ _ he,finsum_eq_sum w hw]
  apply Finset.sum_congr rfl
  intro a _
  rw [finsum_eq_single _ (h a),if_pos rfl]
  exact fun _ hn => if_neg (Ne.symm hn)

def rowPart (u : Plane) (F B : Config) (t : ℝ) (x : Plane) : ℤ :=
  fiberSum (areaMap u) t (fun a => B a * F (x-a))

variable {F B C : Config} {u : Plane}

theorem rowPart_total (hb : Bornology.IsBounded (support F)) (hl : LocFinite (support B))
    (u x : Plane) : ∑ᶠ t, rowPart u F B t x = conv F B x :=
  fiberSum_total _ (conv_finite hb hl x)

theorem rowPart_zero (he : ∀ a, areaMap u a = t → B a = 0) (F : Config) (x : Plane) :
    rowPart u F B t x = 0 := by
  apply finsum_eq_zero_of_forall_eq_zero
  intro a
  split
  · rename_i h
    simp only [he _ h,zero_mul]
  · rfl

theorem rowPart_sub (hb : Bornology.IsBounded (support F)) (hl : LocFinite (support B))
    (hk : LocFinite (support C)) (u : Plane) (t : ℝ) (x : Plane) :
    rowPart u F (B-C) t x = rowPart u F B t x - rowPart u F C t x := by
  have hf (b : Config) (h : LocFinite (support b)) :
      (support fun a => if areaMap u a = t then b a * F (x-a) else 0).Finite :=
    (conv_finite hb h x).subset fun _ hn he => hn (by simp only [he,ite_self])
  simp only [rowPart,fiberSum,Pi.sub_apply,sub_mul]
  rw [← finsum_sub_distrib (hf B hl) (hf C hk)]
  congr 1
  funext a
  split <;> simp

theorem rowPart_move (u : Plane) (F B : Config) (t : ℝ) (x d : Plane) :
    rowPart u F (fun a => B (a+d)) t x =
      rowPart u F B (t + areaMap u d) (x+d) := by
  apply finsum_eq_of_bijective _ (Equiv.addRight d).bijective
  intro a
  simp only [Equiv.coe_addRight,map_add,add_left_inj,add_sub_add_right_eq_sub]

end PlanarTiling.Shift
