import PlanarTiling.ColorBlocks

/-! Coverage of any union of connected components is exactly
its strip target, in the sense used by Lemma 12.1. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}

open Shift

def part (A : Region) (S : Set ℝ) : Region := {p ∈ A | p.1 ∈ S}
def band (Ω : Region) (S : Set ℝ) : Set ℝ := {x | ∃ b ∈ S, x-b ∈ foot Ω}

theorem part_subset (A : Region) (S : Set ℝ) : part A S ⊆ A := fun _ hp => hp.1

theorem part_cols (h : S ⊆ cols A) : cols (part A S) = S := by
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ha.2
  intro hx
  obtain ⟨a,ha,rfl⟩ := h hx
  exact ⟨a,⟨ha,hx⟩,rfl⟩

theorem Typical.band_iff (hp : Typical Ω A p) (hs : Block Ω (cols A) S)
    {z : Plane} (hz : z ∈ A) (hz' : p-z ∈ Ω) : p.1 ∈ band Ω S ↔ z.1 ∈ S := by
  have h₀ := hp.2.1 ⟨z,hz⟩ hz'
  constructor
  · rintro ⟨b,hb,he⟩
    obtain ⟨a,ha,rfl⟩ := hs.1 hb
    exact hs.2 _ hb _ (col_mem ⟨z,hz⟩) (hp.1 ⟨a,ha⟩ ⟨z,hz⟩ he h₀)
  exact fun h => ⟨z.1,h,h₀⟩

theorem Block.solves (h : Block Ω (cols A) S) (hm : MeasurableSet Ω) (hc : Covers Ω A) :
    Solves Ω (lamp (part A S)) (lamp (strip (band Ω S))) := by
  filter_upwards [typical_ae hm hc] with p hp
  obtain ⟨a,⟨ha,ha'⟩,hu⟩ := hp.2.2
  have he : p ∈ strip (band Ω S) ↔ a ∈ part A S :=
    (hp.band_iff h ha ha').trans (and_iff_right ha).symm
  rw [conv,finsum_eq_single _ a,lamp_on ha',mul_one]
  · by_cases h' : a ∈ part A S
    · rw [lamp_on h',lamp_on (he.mpr h')]
    rw [lamp_off h',lamp_off (mt he.mp h')]
  intro b hb
  by_cases he' : b ∈ part A S
  · rw [lamp_off (show p-b ∉ Ω from fun e => hb (hu b ⟨he'.1,e⟩)),mul_zero]
  rw [lamp_off he',zero_mul]

theorem Block.accounts (h : Block Ω (cols A) S) (ha : Admissible Ω)
    (hm : MeasurableSet Ω) (hc : Covers Ω A) :
    ∀ᵐ p ∂volume, Strip.Accounts Ω (band Ω S) (fun a : ↥(part A S) => a.val) p :=
  Strip.account_labels ha.1 ((hc.locFinite ha).mono (part_subset A S))
    (h.solves hm hc) Subtype.val_injective Subtype.range_coe_subtype

end PlanarTiling.Project
