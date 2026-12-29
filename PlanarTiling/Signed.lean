import PlanarTiling.Localize
import PlanarTiling.Saturation

/-! Lemma 9.1(i). The exceptional null set is removed on a single
countable orbit. Neither the localization nor dilation needs positivity
of the weights. -/
noncomputable section
namespace PlanarTiling
open Set MeasureTheory Filter Function
namespace Shift

open Classical in
def lamp (S : Region) (x : Plane) : ℤ := if x ∈ S then 1 else 0

theorem lamp_on {S : Region} {x : Plane} (h : x ∈ S) : lamp S x = 1 := if_pos h
theorem lamp_off {S : Region} {x : Plane} (h : x ∉ S) : lamp S x = 0 := if_neg h

theorem lamp_support (S : Region) : support (lamp S) = S := by
  ext x
  simp [mem_support,lamp]

theorem lamp_bound (S : Region) (x : Plane) : (lamp S x).natAbs ≤ 1 := by
  unfold lamp
  split <;> decide

theorem orbit_slice {Ω : Region} (ha : Admissible Ω) {M : Config} (hc : (support M).Countable)
    (h : ∀ᵐ x ∂volume, conv (lamp Ω) M x = 0) :
    ∃ F : Config, support F ⊆ Ω ∧ F ≠ 0 ∧ conv F M = 0 := by
  classical
  let H := AddSubgroup.closure (range (fun a : ↥(support M) => a.val))
  letI : Countable ↥(support M) := hc.to_subtype
  letI : Countable H := countable_generated _
  have hs (a : Plane) (h : M a ≠ 0) : a ∈ H := AddSubgroup.subset_closure ⟨⟨a,h⟩,rfl⟩
  have ho := ae_orbit H h
  obtain ⟨x,hx,he⟩ : ∃ x ∈ Ω, ∀ g : H, conv (lamp Ω) M (x+(g:Plane)) = 0 := by
    by_contra hn
    apply ha.2.2.ne'
    apply measure_mono_null _ (ae_iff.mp ho)
    exact fun y hy hgood => hn ⟨y,hy,hgood⟩
  let S := Ω ∩ {y | y-x ∈ H}
  refine ⟨lamp S,by rw [lamp_support]; exact inter_subset_left,?_,?_⟩
  · exact support_nonempty_iff.mp (by rw [lamp_support]; exact ⟨x,hx,by simp⟩)
  funext y
  by_cases hy : y-x ∈ H
  · have eq : conv (lamp Ω) M y = 0 := by
      simpa only [add_sub_cancel] using he ⟨y-x,hy⟩
    rw [Pi.zero_apply,← eq]
    apply finsum_congr
    intro a
    by_cases hma : M a = 0
    · simp [hma]
    have h' : y-a-x ∈ H := by rw [sub_right_comm]; exact H.sub_mem hy (hs a hma)
    simp only [lamp,S,mem_inter_iff,mem_setOf_eq,h',and_true]
  · apply finsum_eq_zero_of_forall_eq_zero
    intro a
    by_cases hma : M a = 0
    · simp [hma]
    have hn : y-a ∉ S := by
      intro ha
      have e : y-a-x ∈ H := ha.2
      rw [sub_right_comm] at e
      exact hy (by simpa only [sub_add_cancel] using H.add_mem e (hs a hma))
    rw [lamp_off hn,mul_zero]

theorem signed_annihilator {Ω : Region} (ha : Admissible Ω) {M : Config}
    (hl : FLC (support M)) (h : ∀ᵐ x ∂volume, conv (lamp Ω) M x = 0) :
    ∃ H : Pol, H ≠ 0 ∧ act H M = 0 := by
  obtain ⟨F,hf,hne,hz⟩ := orbit_slice ha hl.localfinite.countable h
  exact localization (ha.1.subset hf) hne hl hz

def ProductZero (M : Config) : Prop :=
  ∃ (s : Finset Plane) (v : Plane → Plane), (∀ i ∈ s, v i ≠ 0) ∧
    act (differences s v) M = 0

theorem signed_differences {Ω : Region} (ha : Admissible Ω) {M : Config}
    (hl : FLC (support M)) {B : ℕ} (hb : ∀ x, (M x).natAbs ≤ B)
    (h : ∀ᵐ x ∂volume, conv (lamp Ω) M x = 0) : ProductZero M := by
  obtain ⟨H,hn,hH⟩ := signed_annihilator ha hl h
  exact polynomial_product hb hn hH

end Shift
end PlanarTiling
