import PlanarTiling.CopiesOfFactors

/-! The missing-pattern argument for a minimal hull. If a factor
has arbitrarily large holes, its zero configuration occurs as the
factor of a pointed limit of the original configuration. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function Filter Metric
variable {f : Config} {p : Pol}

theorem vanish_limit (hl : FLC (support f)) (hb : Limited f) (hd : DenseSites (support f))
    (hh : ¬DenseSites (support (act p f))) :
    ∃ g, PointedCopy g f ∧ act p g = 0 := by
  obtain ⟨R,hR,hr⟩ := hd
  choose z hz using fun n : ℕ => empty_windows hh (n+R) (by positivity)
  choose a ha he using fun n => hr (z n)
  let u := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨g,hg⟩ := pointed_compact hl hb ha u
  refine ⟨g,?_,?_⟩
  · intro W hw
    obtain ⟨n,hn⟩ := (hg W hw).exists
    exact ⟨a n,ha n,hn⟩
  funext x
  obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
  have ht : ∀ᶠ n in (u : Filter ℕ), N ≤ n :=
    (eventually_ge_atTop N).filter_mono (Ultrafilter.of_le _)
  obtain ⟨n,hx,hn⟩ := ((hg.operator p x).and ht).exists
  rw [hx,move_act]
  apply hz n
  have e : dist (x+a n) (a n) = ‖x‖ := by rw [dist_eq_norm,add_sub_cancel_right]
  have hnr : (N:ℝ) ≤ n := by exact_mod_cast hn
  linarith [dist_triangle (x+a n) (a n) (z n),dist_comm (z n) (a n),he n]

theorem MinimalHull.factor_dense (hm : MinimalHull f) (hl : FLC (support f))
    (hb : Limited f) (hn : f ≠ 0) (h : act p f ≠ 0) : DenseSites (support (act p f)) := by
  by_contra hh
  obtain ⟨g,hg,he⟩ := vanish_limit hl hb (hm.dense hn) hh
  exact h ((hm g hg.local).act_zero he)

theorem minimal_dichotomy (hm : MinimalHull f) (hl : FLC (support f)) (hb : Limited f)
    (hn : f ≠ 0) (h : ProductZero f) : Structured f := by
  obtain ⟨g,hg,s,v,hw,_⟩ := minimize (C := {f}) ⟨f,rfl,h⟩
  obtain rfl : g = f := hg
  apply hw.dichotomy hn hb hl
  intro i hi
  exact (hm.factor_dense hl hb hn (p := differences (s.erase i) v) (hw.erase_ne hi)).wide

theorem family_dichotomy {C : Set Config}
    (hl : ∀ f ∈ C, FLC (support f)) (hb : ∀ f ∈ C, Limited f)
    (hd : ∀ f ∈ C, DenseSites (support f))
    (hc : ∀ f ∈ C, ∀ g, PointedCopy g f → g ∈ C)
    (hn : ∃ f ∈ C, ProductZero f) : ∃ f ∈ C, Structured f := by
  obtain ⟨f,hf,s,v,hw,hmin⟩ := minimize hn
  refine ⟨f,hf,hw.dichotomy (support_nonempty_iff.mp (hd _ hf).nonempty) (hb _ hf) (hl _ hf) ?_⟩
  intro i hi
  apply DenseSites.wide
  by_contra hh
  obtain ⟨g,hg,he⟩ := vanish_limit (hl _ hf) (hb _ hf) (hd _ hf)
    (p := differences (s.erase i) v) hh
  exact (Finset.card_erase_lt_of_mem hi).not_ge
    (hmin _ (hc _ hf _ hg) _ v (fun a ha => hw.nz a (Finset.mem_of_mem_erase ha)) he)

end PlanarTiling.Shift
