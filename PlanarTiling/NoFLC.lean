import PlanarTiling.OuterPeriod
import PlanarTiling.LatticeReduction

/-! Corollary 6.2 for all complements of the example. The proof
uses finite labels and a single vertical slice, with no appeal to a
general periodic tiling theorem for polygons or FLC tilings. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function Masks
open scoped Pointwise
variable {Λ : Region} {u v : Plane}

theorem star_period_of_carrier (hc : Covers starTile Λ)
    (hd : det u v ≠ 0) (h : CosetCover Λ u v) (hu : u.1 ≠ 0) : HasPeriod Λ := by
  obtain ⟨t,c,ht,hm,he⟩ := integer_return hc hd h
  obtain ⟨g,r,h3,h4,hg⟩ := oblique_flat hu ht hm he
  obtain ⟨ρ,hr,hρ⟩ := cut_or_unit u.1
  obtain ⟨f,h1,h2,hf⟩ := horizontal_flat hu ht hm hr
  rcases hρ with ⟨hr',ha⟩|hr'
  · exact period_from_edges (flat_edges hc h h1 h2 h3 h4 hf hr' ha hg)
  have hz := restrict_reflected h h1 h2 (reflected_corners hc)
  rcases lt_or_ge 0 (ρ alpha) with hα|hα
  · apply period_start
    rw [← start_phase hf hr' hα]
    exact hz _
  · apply period_end hg
    rw [← end_phase hf hr' hα]
    exact restrict_reflected h h3 h4 (hz _) _

theorem star_no_carrier (hc : Covers starTile Λ) (hd : det u v ≠ 0) :
    ¬CosetCover Λ u v := by
  intro h
  have hl : FLC Λ := by
    obtain ⟨R,hr,hR⟩ := h
    have he : Λ ⊆ lattice u v + R := by
      intro x hx
      obtain ⟨r,h1,h2⟩ := hR _ hx
      exact ⟨x-r,h2,r,h1,sub_add_cancel _ _⟩
    have hL : FLC (lattice u v) := by
      apply LocFinite.mono (lattice_locFinite hd)
      rintro _ ⟨a,ha,b,hb,rfl⟩
      exact (Corner.spanL u v).sub_mem ha hb
    exact (hL.add_finite hr).mono he
  apply star_no_period_flc hc hl
  by_cases hu : u.1 = 0
  · have hv : v.1 ≠ 0 := fun he => hd (by simp [det,hu,he])
    have hs : det v u ≠ 0 := by
      rw [show det v u = -det u v by unfold det; ring]
      exact neg_ne_zero.mpr hd
    exact star_period_of_carrier hc hs (h.enlarge (lat_second _ _) (lat_first _ _)) hv
  exact star_period_of_carrier hc hd h hu

end PlanarTiling.Shift

namespace PlanarTiling
open Shift

theorem star_no_flc (Λ : Region) (hc : Covers starTile Λ) : ¬FLC Λ := by
  intro hl
  obtain ⟨Γ,hg,_,⟨u,v,hd,hh,_⟩,_⟩ := star_lattice_case hc hl
  rw [lamp_support] at hh
  exact star_no_carrier hg hd hh

end PlanarTiling
