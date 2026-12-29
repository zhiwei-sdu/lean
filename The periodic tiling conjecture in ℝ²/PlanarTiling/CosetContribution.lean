import PlanarTiling.IndicatorComb
import PlanarTiling.ModeRigidity

/-! Evaluate each coset by reindexing the convolution and then sum
the disjoint contributions. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory
open scoped Pointwise
variable {I : Type} [Fintype I] {K : Type} [Field K]
open Metric
variable {t h R : ℝ} {P D : Set ℝ} {z c : ℂ} {w : Signal} {b : I → ℝ}
open scoped Classical

theorem line_sum (hh : h ≠ 0) (g w : Signal) (x y : ℝ) :
    sum g ((line y h).indicator w) x =
      ∑ᶠ n : ℤ, w (y+n*h) * g (x-(y+n*h)) := by
  rw [← finsum_mem_range (f := fun a => w a * g (x-a)) (line_injective y hh),
    finsum_mem_def]
  apply finsum_congr
  intro a
  by_cases ha : a ∈ line y h
  · exact (congrArg (fun z => z * g (x-a)) (indicator_of_mem ha w)).trans
      (indicator_of_mem ha (fun a => w a * g (x-a))).symm
  rw [indicator_of_notMem ha,zero_mul]
  exact (indicator_of_notMem ha (fun a => w a * g (x-a))).symm

theorem mode_line (hh : h ≠ 0) (hf : Mode w h z) (hz : z ≠ 0) (P : Set ℝ) (x y : ℝ) :
    sum (lit P) ((line y h).indicator w) x = w y * comb P h z (x-y) := by
  rw [line_sum hh,comb,mul_finsum]
  apply finsum_congr
  intro n
  rw [hf.orbit hz,← sub_sub,mul_comm (_^n),mul_assoc]

theorem sum_rows {J : Type} (s : Finset J) (v : J → Signal) (g : Signal)
    (hg : Bornology.IsBounded (support g))
    (hl : ∀ j ∈ s, LocFinite (support (v j))) (x : ℝ) :
    sum g (∑ j ∈ s, v j) x = ∑ j ∈ s, sum g (v j) x := by
  simp only [sum,Finset.sum_apply,Finset.sum_mul]
  exact finsum_sum_comm _ _ fun j hj => finite_sum hg (hl j hj) _

theorem split_grid (ha : Apart b h) (hw : OnGrid (support w) (range b) h) :
    w = ∑ i, (line (b i) h).indicator w := by
  classical
  ext x
  rw [Finset.sum_apply]
  by_cases hx : w x = 0
  · exact hx.trans (Finset.sum_eq_zero fun i _ => by simp [indicator,hx]).symm
  obtain ⟨y,⟨i,rfl⟩,n,he⟩ := hw x hx
  have hi : x ∈ line (b i) h := ⟨n,he.symm⟩
  rw [Finset.sum_eq_single i,indicator_of_mem hi]
  · intro j _ hne
    exact indicator_of_notMem (fun hj => hne (ha.unique hj hi)) _
  simp

theorem mode_formula (hh : 0 < h) (hb : Bornology.IsBounded P) (ha : Apart b h)
    (hw : OnGrid (support w) (range b) h) (hf : Mode w h z) (hz : z ≠ 0) (x : ℝ) :
    sum (lit P) w x = ∑ j, w (b j) * comb P h z (x + -b j) := by
  have hg : Bornology.IsBounded (support (lit P)) := by rwa [lit_support]
  have hl (j : I) : LocFinite (support ((line (b j) h).indicator w)) :=
    (line_local _ hh.ne').mono support_indicator_subset
  calc
    sum (lit P) w x = sum (lit P) (∑ j, (line (b j) h).indicator w) x :=
      congrArg (fun u => sum (lit P) u x) (split_grid ha hw)
    _ = _ := by
      rw [sum_rows _ _ _ hg (fun j _ => hl j)]
      simp only [mode_line hh.ne' hf hz,sub_eq_add_neg]

theorem active_comb (hh : 0 < h) (hm : MeasurableSet P) (hb : Bornology.IsBounded P)
    (ha : Apart b h) (hw : OnGrid (support w) (range b) h) (hf : Mode w h z)
    (hz : z ≠ 0) (he : Constant (lit P) w c) {i : I} (hn : w (b i) ≠ 0) :
    ∃ d, ∀ᵐ x ∂volume, comb P h z x = d := by
  apply mode_rigidity (a := fun j => w (b j)) (c := c) hh (comb_mode _ _ hz) hz
    (comb_palette hb hh.ne' z) (comb_measurable hm hb hh.ne' z) hn ha.neg
  filter_upwards [he] with x hx
  exact (mode_formula hh hb ha hw hf hz x).symm.trans hx

end PlanarTiling.Frequency
