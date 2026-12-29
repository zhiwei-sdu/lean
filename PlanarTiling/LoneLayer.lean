import PlanarTiling.CopyColumn

/-! The full collection of isolated columns has a doubly periodic
replacement. Its vertical period is supplied by Lemma 8.2. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}
variable {Z : Set ℝ} {t : ℝ} {I : Type*} {d₀ : I → ℝ}

open Shift

theorem finite_product (hs : LocFinite S) (ht : LocFinite T) : LocFinite (S ×ˢ T) := by
  intro W hw
  have hf := hs _ (hw.isCompact_closure.image continuous_fst).isBounded
  have hg := ht _ (hw.isCompact_closure.image continuous_snd).isBounded
  apply (hf.prod hg).subset
  rintro p ⟨⟨hp,hp'⟩,hw'⟩
  exact ⟨⟨hp,mem_image_of_mem _ (subset_closure hw')⟩,hp',mem_image_of_mem _ (subset_closure hw')⟩

theorem solve_hits (h : ∀ᵐ p ∂volume, HitLaw Ω A S p) : Solves Ω (lamp A) (lamp (strip S)) := by
  filter_upwards [h] with p hp
  rw [conv]
  by_cases hs : p.1 ∈ S
  · obtain ⟨a,ha,hx⟩ := hp.1.mp hs
    rw [finsum_eq_single _ a,lamp_on ha,lamp_on hx,one_mul,lamp_on (show p ∈ strip S from hs)]
    intro b hb
    by_cases h' : b ∈ A
    · rw [lamp_off (show p-b ∉ Ω from fun he => hb (hp.2 _ h' _ ha he hx)),mul_zero]
    rw [lamp_off h',zero_mul]
  rw [lamp_off (show p ∉ strip S from hs)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro b
  by_cases h' : b ∈ A
  · rw [lamp_off (show p-b ∉ Ω from fun he => hs (hp.1.mpr ⟨b,h',he⟩)),mul_zero]
  rw [lamp_off h',zero_mul]

theorem lone_layer (ha : Admissible Ω) (hm : MeasurableSet Ω) (hc : Covers Ω A)
    (hl : LocFinite (cols A)) (hr : Repeats (cols A) t) :
    Strip.Periodized Ω (band Ω (lone Ω (cols A))) t := by
  let J := lone Ω (cols A)
  have hj := lone_period hr Ω
  by_cases hn : J.Nonempty
  · obtain ⟨b,hb⟩ := hn
    obtain ⟨v,hv,hp⟩ := column_period ha hm
    have he := hp A hc b hb
    refine ⟨J ×ˢ levels A b,finite_product (hl.mono (lone_subset _ _))
      (level_flc ha hc b).localfinite,solve_hits (copied_law hm hc hb),v,hv,?_,1,
      one_pos,0,?_⟩
    · intro p
      simp only [mem_prod,Prod.fst_add,Prod.snd_add,add_zero]
      exact and_congr_right fun _ => he _
    intro p
    simp only [mem_prod,Prod.fst_add,Prod.snd_add,add_zero,Nat.cast_one,one_mul]
    exact and_congr_left fun _ => hj _
  have h₀ : lone Ω (cols A) = ∅ := not_nonempty_iff_eq_empty.mp hn
  refine ⟨∅,fun W _ => by simp,?_,1,one_pos,fun _ => Iff.rfl,1,one_pos,0,fun _ => Iff.rfl⟩
  apply solve_hits
  rw [h₀]
  exact Eventually.of_forall fun _ => by simp [HitLaw,band]

end PlanarTiling.Project
