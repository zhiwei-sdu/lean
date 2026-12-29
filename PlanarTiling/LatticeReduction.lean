import PlanarTiling.SinglePeriod
import PlanarTiling.Sharp

/-! Reducing a positive level-one problem to a bounded binary array
on finitely many lattice cosets. Containment alone puts no periodicity
requirement on the array. -/
noncomputable section
namespace PlanarTiling.Shift
open Function Set
variable {Ω Λ : Region} {L : AddSubgroup Plane} {f G : Config}

def LatticeCase (f : Config) : Prop :=
  ∃ U V, det U V ≠ 0 ∧ CosetCover (support f) U V ∧
    ∃ s v, Shortest f s v ∧ (∀ i ∈ s, v i ∈ lattice U V) ∧
      ∀ i ∈ s, ∀ j ∈ s, j ≠ i → det (v i) (v j) ≠ 0

theorem reduce_target (ha : Admissible Ω) (hb : Binary f)
    (hl : FLC (support f)) (hd : DenseSites (support f)) (hr : Residues L (support f))
    (ht : TargetPeriods L G) (hc : Solves Ω f G) (hn : ∃ u ∈ L, u ≠ 0) :
    (∃ g, Binary g ∧ LocFinite (support g) ∧ Solves Ω g G ∧ FullIn L g) ∨
    ∃ g, Binary g ∧ FLC (support g) ∧ DenseSites (support g) ∧ Residues L (support g) ∧
      Solves Ω g G ∧ LatticeCase g ∧ ¬(∃ u, u ≠ 0 ∧ Invariant g u) := by
  obtain ⟨u,hL,hu⟩ := hn
  have hp : ProductZero f := by
    obtain ⟨B,hB⟩ := hb.limited
    apply differences_of_periodic ha hl hB hu
    filter_upwards [hc,hc.moved ht hL] with x hx hy
    rw [hx,← conv_shift]
    exact hy.symm
  obtain ⟨g,hg,hs⟩ := structured_along hl hb.limited hd hr hp
  have gb := hg.local.binary hb
  have gl := hg.local.finite hl
  have gd := hg.local.dense hd
  have gr := hg.residues hr
  have gc := hg.solves ha.1 ht hc
  by_cases h : ∃ v, v ≠ 0 ∧ Invariant g v
  · exact Or.inl (single_period_target ha.1 gb gl gd gr ht gc h)
  exact Or.inr ⟨g,gb,gl,gd,gr,gc,hs.resolve_left h,h⟩

theorem reduce_tiling (ha : Admissible Ω) (hc : Covers Ω Λ) (hl : FLC Λ) :
    (∃ Γ, Covers Ω Γ ∧ Full Γ) ∨
    ∃ Γ, Covers Ω Γ ∧ FLC Γ ∧ LatticeCase (lamp Γ) ∧ ¬HasPeriod Γ := by
  have ht : TargetPeriods ⊤ 1 := fun _ _ _ => rfl
  have hn : ∃ u ∈ (⊤ : AddSubgroup Plane), u ≠ 0 := ⟨(1,0),by simp,by simp⟩
  rcases reduce_target ha (lamp_binary Λ) (by rwa [lamp_support])
      (by rw [lamp_support]; exact dense_of_tiling ha hc)
      (all_residues _) ht (conv_one hc) hn with ⟨g,hg,hf,hs,hw⟩|⟨g,hg,hf,_,_,hs,hw,hp⟩
  · exact Or.inl ⟨_,hs.covers hg hf.countable,hw.full⟩
  refine Or.inr ⟨_,hs.covers hg hf.localfinite.countable,hf,by rwa [hg.lamp_eq],?_⟩
  rintro ⟨v,hv,hv'⟩
  refine hp ⟨v,hv,fun x => ?_⟩
  rw [← hg.lamp_eq]
  by_cases h : x ∈ support g
  · rw [lamp_on h,lamp_on ((hv' _).mp h)]
  · rw [lamp_off h,lamp_off (mt (hv' _).mpr h)]

theorem star_no_period_flc (hc : Covers starTile Λ) (hl : FLC Λ) : ¬HasPeriod Λ := by
  intro hp
  obtain ⟨Γ,h1,h2⟩ := full_of_periodic_flc star_admissible hc hl hp
  exact star_no_full Γ h1 h2

theorem star_lattice_case (hc : Covers starTile Λ) (hl : FLC Λ) :
    ∃ Γ, Covers starTile Γ ∧ FLC Γ ∧ LatticeCase (lamp Γ) ∧ ¬HasPeriod Γ := by
  apply (reduce_tiling star_admissible hc hl).resolve_left
  rintro ⟨Γ,h1,h2⟩
  exact star_no_full Γ h1 h2

end PlanarTiling.Shift
