import PlanarTiling.StableStrip

/-! Reduce all existence and nonexistence statements to a bounded
Borel subset of the given null-measurable tile. This reduction
preserves the entire set of complements. -/
noncomputable section
namespace PlanarTiling
open Set Filter MeasureTheory

variable {V Ω Λ : Region}

theorem Covers.congr_tile (hc : Covers Ω Λ) (h : V =ᶠ[ae volume] Ω) : Covers V Λ := by
  refine ⟨hc.1,?_⟩
  letI := hc.1.to_subtype
  have he : ∀ᵐ x ∂volume, ∀ a : ↥Λ, x-a.val ∈ V ↔ x-a.val ∈ Ω := by
    apply ae_all_iff.mpr
    intro a
    filter_upwards [(plane_translate a.val).quasiMeasurePreserving.ae h] with x hx
    exact Iff.of_eq hx
  filter_upwards [hc.2,he] with x hx hy
  obtain ⟨a,⟨ha,hx⟩,hu⟩ := hx
  exact ⟨a,⟨ha,(hy ⟨a,ha⟩).mpr hx⟩,fun b hb => hu b ⟨hb.1,(hy ⟨b,hb.1⟩).mp hb.2⟩⟩

theorem borel_subtile (ha : Admissible Ω) :
    ∃ V ⊆ Ω, MeasurableSet V ∧ Admissible V ∧ V =ᶠ[ae volume] Ω ∧
      ∀ Λ : Region, Covers V Λ ↔ Covers Ω Λ := by
  obtain ⟨V,hv,hm,he⟩ := ha.2.1.exists_measurable_subset_ae_eq
  exact ⟨V,hv,hm,⟨ha.1.subset hv,hm.nullMeasurableSet,by rw [measure_congr he]; exact ha.2.2⟩,
    he,fun _ => ⟨fun h => h.congr_tile he.symm,fun h => h.congr_tile he⟩⟩

def BorelStable : Prop :=
  ∀ Ω, MeasurableSet Ω → Tile Ω → (∀ Λ, Covers Ω Λ → ¬ FLC Λ) → StableStrips Ω

theorem A_of_borel_stable (h : BorelStable) : TheoremA := by
  intro Ω ht
  obtain ⟨V,_,hm,ha,_,he⟩ := borel_subtile ht.1
  obtain ⟨Λ,hc⟩ := ht.2
  have hv : Tile V := ⟨ha,Λ,(he _).mpr hc⟩
  by_cases hf : ∃ A, Covers V A ∧ FLC A
  · obtain ⟨A,ht',hp⟩ := (periodic_iff_flc ha).mpr hf
    exact ⟨A,(he A).mp ht',full_realizes ha ht' hp⟩
  · obtain ⟨A,ht',hr⟩ := (h V hm hv (fun A h₁ h₂ => hf ⟨A,h₁,h₂⟩)).normal ha
    exact ⟨A,(he A).mp ht',hr⟩

end PlanarTiling
