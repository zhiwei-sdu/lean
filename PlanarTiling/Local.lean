import PlanarTiling.Plane

/-! Every tiling by a bounded positive-measure set has finitely many centers
in each bounded window. This also applies to non-Borel tiles. -/

noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace PlanarTiling

variable {Ω Λ : Region}

theorem plane_translate (a : Plane) :
    MeasurePreserving (fun x : Plane => x-a) volume volume :=
  (measurePreserving_sub_right volume a.1).prod (measurePreserving_sub_right volume a.2)

theorem tile_disjoint (hc : Covers Ω Λ) {a b : Plane}
    (ha : a ∈ Λ) (hb : b ∈ Λ) (h : a ≠ b) :
    AEDisjoint volume ((fun x => x-a) ⁻¹' Ω) ((fun x => x-b) ⁻¹' Ω) := by
  apply measure_mono_null _ (ae_iff.mp hc.2)
  intro x hx hu
  exact h (hu.unique ⟨ha,hx.1⟩ ⟨hb,hx.2⟩)

theorem centers_finite (ha : Admissible Ω) (hc : Covers Ω Λ) {s : Region}
    (hs : Bornology.IsBounded s) : (Λ ∩ s).Finite := by
  classical
  by_contra hinf
  have hb : volume (s + Ω) < ⊤ := (hs.add ha.1).measure_lt_top
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_mul_gt ha.2.2.ne' hb.ne
  obtain ⟨t,ht,he⟩ := Set.Infinite.exists_subset_card_eq hinf n
  let f : Plane → Region := fun a => (fun x => x-a) ⁻¹' Ω
  have hm (a : Plane) : NullMeasurableSet (f a) volume :=
    ha.2.1.preimage (plane_translate a).quasiMeasurePreserving
  have hv (a : Plane) : volume (f a) = volume Ω :=
    (plane_translate a).measure_preimage ha.2.1
  have hsub : (⋃ a ∈ t, f a) ⊆ s + Ω := by
    intro x hx
    obtain ⟨a,ha'⟩ := mem_iUnion.mp hx
    obtain ⟨hat,hx'⟩ := mem_iUnion.mp ha'
    exact ⟨a,(ht hat).2,x-a,hx',add_sub_cancel _ _⟩
  have hv' := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset₀ (f := f) (fun _ hx _ hy hne =>
    tile_disjoint hc (ht hx).1 (ht hy).1 hne) (fun a _ => hm a)] at hv'
  apply hn.not_ge
  calc
    _ = ∑ _a ∈ t, volume Ω := by rw [Finset.sum_const,he,nsmul_eq_mul]
    _ = ∑ a ∈ t, volume (f a) := Finset.sum_congr rfl fun a _ => (hv a).symm
    _ ≤ _ := hv'

end PlanarTiling
