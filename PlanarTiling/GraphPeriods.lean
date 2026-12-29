import PlanarTiling.LatticeTarget
import PlanarTiling.StarGraph

/-! The unrestricted target and a graph formulation. All existential
quantifiers range over tilings of the same tile. The finite-label
witness need not be the doubly periodic witness. -/
noncomputable section
namespace PlanarTiling
open Function Set Shift Corner Relation
open scoped Pointwise
variable {Ω Λ : Region}

theorem periodize_flc (ha : Admissible Ω) (hc : Covers Ω Λ) (hf : FLC Λ) :
    ∃ Γ, Covers Ω Γ ∧ Full Γ := by
  have ht : TargetPeriods ⊤ 1 := fun _ _ _ => rfl
  have hn : ∃ u ∈ (⊤ : AddSubgroup Plane), u ≠ 0 := ⟨(1,0),by simp,by simp⟩
  obtain ⟨g,hb,hl,hs,hg⟩ := periodic_target ha (lamp_binary Λ) (by rwa [lamp_support])
    (by rw [lamp_support]; exact dense_of_tiling ha hc) (all_residues _)
    (fun _ => Or.inr rfl) ht (conv_one hc) hn
  exact ⟨_,hs.covers hb hl.countable,hg.full⟩

theorem full_flc (hl : LocFinite Λ) (hf : Full Λ) : FLC Λ := by
  obtain ⟨u,v,hd,hu,hv⟩ := hf
  have he : FLC (lattice u v) := by
    apply (lattice_locFinite hd).mono
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact (spanL _ _).sub_mem ha hb
  apply (he.add_finite (hl _ (domain_bdd u v))).mono
  intro x hx
  obtain ⟨y,hy,a,b,rfl⟩ := domain_rep hd hu hv hx
  exact ⟨a • u+b • v,⟨a,b,rfl⟩,y,hy,by change a • u+b • v+y = _; abel⟩

theorem periodic_iff_flc (ha : Admissible Ω) :
    (∃ Γ, Covers Ω Γ ∧ Full Γ) ↔ ∃ Λ, Covers Ω Λ ∧ FLC Λ := by
  constructor
  · rintro ⟨Γ,hc,hf⟩
    exact ⟨Γ,hc,full_flc (hc.locFinite ha) hf⟩
  · rintro ⟨Λ,hc,hf⟩
    exact periodize_flc ha hc hf

theorem graph_periods (ha : Admissible Ω) :
    ∃ r : ℝ, 0 < r ∧ ∃ n : ℕ,
      (∀ Λ, Covers Ω Λ →
        (∀ x ∈ Λ, ∀ y ∈ Λ, ReflTransGen (Near Λ r) x y) ∧
        (∀ x, (neighbors Λ r x).Finite ∧ (neighbors Λ r x).ncard ≤ n)) ∧
      ((∃ Γ, Covers Ω Γ ∧ Full Γ) ↔ ∃ Λ, Covers Ω Λ ∧ (edgeLabels Λ r).Finite) := by
  obtain ⟨r,hr,n,h⟩ := uniform_graph_test ha
  refine ⟨r,hr,n,fun Λ hc => ⟨(h Λ hc).1,(h Λ hc).2.1⟩,?_⟩
  rw [periodic_iff_flc ha]
  exact exists_congr fun Λ => and_congr_right fun hc => (h Λ hc).2.2

theorem star_no_flc_via_periodization (Λ : Region) (hc : Covers starTile Λ) : ¬FLC Λ := by
  intro hf
  obtain ⟨Γ,hΓ,hp⟩ := periodize_flc star_admissible hc hf
  exact star_no_full Γ hΓ hp

end PlanarTiling
