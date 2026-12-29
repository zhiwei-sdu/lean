import PlanarTiling.Changes

/-! Counting weighted intervals on a circle. Use the two successive
copies of a half-open fundamental interval. -/

noncomputable section
namespace PlanarTiling.Intervals
open Set Mixed

variable {ι : Type*} [Fintype ι] {a b : ι → ℝ} {w : ι → ℤ}
    {h : ℝ} {k : ℤ} {A : Type*} [AddCommGroup A]

def folded (h a b y : ℝ) : ℤ :=
  bit (y ∈ Ico a b) + bit (y+h ∈ Ico a b)

def clip (h x : ℝ) (j : Bool) : ℝ :=
  if j then max 0 (x-h) else min h x

theorem clip_mono {x y : ℝ} (h : ℝ) (e : x ≤ y) (j : Bool) :
    clip h x j ≤ clip h y j := by
  cases j
  · exact min_le_min le_rfl e
  · exact max_le_max le_rfl (sub_le_sub_right e h)

theorem clipped_count {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 2*h) (u : ℝ) :
    (∑ j : Bool, bit (u ∈ Ico (clip h x j) (clip h y j))) =
    folded h x y u * bit (u ∈ Ico 0 h) := by
  have a : u ∈ Ico (clip h x false) (clip h y false) ↔ u ∈ Ico x y ∧ u ∈ Ico 0 h := by
    simp only [clip,Bool.false_eq_true,if_false,mem_Ico,min_le_iff,lt_min_iff]
    constructor
    · rintro ⟨p,q,r⟩
      have hu := p.resolve_left (not_le.mpr q)
      exact ⟨⟨hu,r⟩,hx.trans hu,q⟩
    · rintro ⟨⟨p,q⟩,_,r⟩
      exact ⟨Or.inr p,r,q⟩
  have b : u ∈ Ico (clip h x true) (clip h y true) ↔ u+h ∈ Ico x y ∧ u ∈ Ico 0 h := by
    simp only [clip,if_true,mem_Ico,max_le_iff,lt_max_iff]
    constructor
    · rintro ⟨⟨p,q⟩,r⟩
      have hu := r.resolve_left (not_lt.mpr p)
      exact ⟨⟨by linarith,by linarith⟩,p,by linarith⟩
    · rintro ⟨⟨p,q⟩,s,_⟩
      exact ⟨⟨s,by linarith⟩,Or.inr (by linarith)⟩
  rw [Fintype.sum_bool,a,b,bit_and,bit_and,add_comm,folded,add_mul]

theorem clip_value (φ : ℝ → A) (hφ : ∀ x, φ (x+h) - φ x = φ h - φ 0) (x : ℝ) :
    ∑ j : Bool, φ (clip h x j) = φ x + φ 0 := by
  rw [Fintype.sum_bool]
  simp only [clip,Bool.false_eq_true,if_true,if_false]
  rcases le_total x h with hx|hx
  · rw [max_eq_left (sub_nonpos.mpr hx),min_eq_right hx,add_comm]
  · rw [max_eq_right (sub_nonneg.mpr hx),min_eq_left hx]
    have e := hφ (x-h)
    rw [sub_add_cancel] at e
    rw [add_comm]
    exact (sub_eq_sub_iff_add_eq_add.mp e).symm

def Constant (h : ℝ) (a b : ι → ℝ) (w : ι → ℤ) (k : ℤ) : Prop :=
  ∀ y ∈ Ico 0 h, ∑ i, w i * folded h (a i) (b i) y = k

theorem folded_test (hh : 0 < h) (hab : ∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 2*h)
    (hc : Constant h a b w k)
    (φ : ℝ → A) (hφ : ∀ x, φ (x+h) - φ x = φ h - φ 0) :
    ∑ i, w i • (φ (b i) - φ (a i)) = k • (φ h - φ 0) := by
  let l := fun p : ι × Bool => clip h (a p.1) p.2
  let r := fun p : ι × Bool => clip h (b p.1) p.2
  have le (p : ι × Bool) : l p ≤ r p := clip_mono h (hab p.1).2.1 _
  have e (y : ℝ) : ∑ p : ι × Bool, w p.1 * bit (y ∈ Ico (l p) (r p)) =
      k * bit (y ∈ Ico 0 h) := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ i, w i * (folded h (a i) (b i) y * bit (y ∈ Ico 0 h)) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [l,r]
        rw [← Finset.mul_sum,← clipped_count (hab i).1 (hab i).2.2]
      _ = _ := by
        simp only [← mul_assoc,← Finset.sum_mul]
        by_cases hy : y ∈ Ico 0 h
        · rw [hc y hy]
        · rw [bit_no hy,mul_zero,mul_zero]
  have e' := test_ends le hh.le e φ
  rw [Fintype.sum_prod_type] at e'
  apply neg_injective
  rw [← Finset.sum_neg_distrib,← smul_neg,neg_sub,← e']
  apply Finset.sum_congr rfl
  intro i _
  simp only [l,r,← Finset.smul_sum,Finset.sum_sub_distrib,clip_value φ hφ,
    add_sub_add_right_eq_sub,← smul_neg,neg_sub]

theorem folded_length (hh : 0 < h) (hab : ∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 2*h)
    (hc : Constant h a b w k) :
    ∑ i, (w i:ℝ) * (b i - a i) = (k:ℝ) * h := by
  simpa only [zsmul_eq_mul,sub_zero] using
    folded_test hh hab hc (fun x => x) (fun x => by simp)

end PlanarTiling.Intervals
