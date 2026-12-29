import PlanarTiling.Pointwise

/-! Distributional mixed differences of boxes via four point evaluations.
Taking a sufficiently small *positive* step handles every half-open edge
without using a boundary convention for a.e. functions. -/

noncomputable section
namespace PlanarTiling.Mixed
open Set Filter
open scoped Topology

open Classical in
def bit (p : Prop) : ℤ := if p then 1 else 0

@[simp] theorem bit_yes {p : Prop} (hp : p) : bit p = 1 := if_pos hp
@[simp] theorem bit_no {p : Prop} (hp : ¬p) : bit p = 0 := if_neg hp

theorem bit_and (p q : Prop) : bit (p ∧ q) = bit p * bit q := by
  by_cases h : p <;> simp [h]

theorem step (x u a : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), bit (a ≤ x-u) - bit (a ≤ x-t-u) = bit (x-a = u) := by
  rcases lt_trichotomy (x-u) a with h|h|h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have h' : 0 < t := ht
    rw [bit_no (by linarith : ¬a ≤ x-u),bit_no (by linarith : ¬a ≤ x-t-u),
      bit_no (by linarith : x-a ≠ u),sub_zero]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have h' : 0 < t := ht
    rw [bit_yes h.ge,bit_no (by linarith : ¬a ≤ x-t-u),bit_yes (by linarith : x-a = u),sub_zero]
  · filter_upwards [Ioo_mem_nhdsGT (show 0 < x-u-a by linarith)] with t ht
    rw [bit_yes h.le,bit_yes (by linarith [ht.2] : a ≤ x-t-u),
      bit_no (by linarith : x-a ≠ u),sub_self]

theorem split_interval {a b : ℝ} (h : a ≤ b) (x : ℝ) :
    bit (x ∈ Ico a b) = bit (a ≤ x) - bit (b ≤ x) := by
  by_cases ha : a ≤ x
  · by_cases hb : b ≤ x
    · simp [mem_Ico,ha,hb,not_lt.mpr hb]
    · simp [mem_Ico,ha,hb,lt_of_not_ge hb]
  · simp [mem_Ico,ha,show ¬ b ≤ x from fun hb => ha (h.trans hb)]

theorem interval {a b : ℝ} (h : a ≤ b) (x u : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      bit (x-u ∈ Ico a b) - bit (x-t-u ∈ Ico a b) =
      bit (x-a = u) - bit (x-b = u) := by
  filter_upwards [step x u a,step x u b] with t ha hb
  rw [split_interval h,split_interval h,← ha,← hb]
  ring

def box (a b c d : ℝ) : Region := Ico a b ×ˢ Ico c d

def delta (f : Plane → ℤ) (x : Plane) (t : ℝ) : ℤ :=
  f x - f (x.1-t,x.2) - f (x.1,x.2-t) + f (x.1-t,x.2-t)

def corners (f : Plane → ℤ) (x : Plane) (a b c d : ℝ) : ℤ :=
  f (x-(a,c)) - f (x-(b,c)) - f (x-(a,d)) + f (x-(b,d))

theorem rectangle {a b c d : ℝ} (h : a ≤ b) (k : c ≤ d) (x u : Plane) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), delta (fun y => bit (y-u ∈ box a b c d)) x t =
    corners (fun v => bit (v=u)) x a b c d := by
  filter_upwards [interval h x.1 u.1,interval k x.2 u.2] with t h1 h2
  have eq := congrArg₂ (fun m n : ℤ => m*n) h1 h2
  simp only [delta,corners,box,mem_prod,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub,bit_and]
  linear_combination eq

theorem delta_sum {ι : Type} (s : Finset ι) (f : ι → Plane → ℤ) (x : Plane) (t : ℝ) :
    delta (fun y => ∑ i ∈ s, f i y) x t = ∑ i ∈ s, delta (f i) x t := by
  simp only [delta,Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem sum_corners (s : Finset Plane) (x : Plane) (a b c d : ℝ) :
    ∑ u ∈ s, corners (fun v => bit (v=u)) x a b c d =
    corners (fun v => bit (v ∈ s)) x a b c d := by
  classical
  have h (v : Plane) : ∑ u ∈ s, bit (v=u) = bit (v ∈ s) := by
    by_cases hv : v ∈ s
    · rw [Finset.sum_eq_single_of_mem v hv,bit_yes rfl,bit_yes hv]
      exact fun u _ hu => bit_no (Ne.symm hu)
    · rw [bit_no hv]
      exact Finset.sum_eq_zero fun u hu => bit_no (by intro e; exact hv (e.symm ▸ hu))
  simp only [corners,Finset.sum_sub_distrib,Finset.sum_add_distrib,h]

end PlanarTiling.Mixed
