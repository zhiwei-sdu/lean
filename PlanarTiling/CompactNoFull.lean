import PlanarTiling.CompactExtreme

/-!
# The obstruction for the 420-rectangle region

This argument excludes every fully periodic complement. It does not
assume that the complement comes from the table construction.
-/
noncomputable section
namespace PlanarTiling.CompactMasks
open Mixed
open Corner (proj atom atomic translated phase separate projected_finite
  horizontal_axis_label)
variable {Λ : Region} {u v : Plane}

theorem force_pair_period (hu : Period Λ u) (hv : Period Λ v)
    (hs : (proj u v '' Λ).Finite) (p q : Plane)
    (h : atomic hs * (atom u v p - atom u v q) = 0) :
    Period Λ (q-p) := by
  rw [mul_sub,sub_eq_zero] at h
  intro x
  have eq := congrArg (fun a : Corner.GR (Corner.Tor u v) => a (proj u v (x+q))) h
  dsimp only at eq
  rw [translated hu hv, translated hu hv,add_sub_cancel_right,add_sub_assoc] at eq
  constructor
  · intro h1
    by_contra h2
    rw [bit_yes h1,bit_no h2] at eq
    contradiction
  · intro h1
    by_contra h2
    rw [bit_yes h1,bit_no h2] at eq
    contradiction

theorem gap_period (hc : Covers paperTile Λ) (B : Window Λ) :
    ∃ r : ℝ, Period Λ (0,rightMark r - leftMark r) := by
  obtain ⟨ρ,hd,h₁,hα⟩ := B.exists_label hc
  have hne : ρ alpha ≠ 0 := hα ▸ one_ne_zero
  obtain ⟨f,hf⟩ := horizontal_axis_label (s := B.s) (t := B.h) hd
  obtain ⟨g,r,hg⟩ := edge_axis_label (s := B.s) B.dpos.ne' hne h₁ (B.level_eq hc)
  have hl : ReadLabel g r := hg
  have hind : det (B.d,B.s) (0,B.h) ≠ 0 := by
    simpa [det] using mul_ne_zero B.dpos.ne' B.hpos.ne'
  have hs := projected_finite paper_admissible hc hind B.hor B.ver
  have hcut := separated_corners hc hind B.hor B.ver f (ρ alpha)
  rw [cut_restriction h₁ hne hf] at hcut
  have hsum := separate g hcut (target r)
  change atomic hs * phase g (target r) (∑ l : Lane, cutSum (B.d,B.s) (0,B.h) l) = 0 at hsum
  rw [map_sum,Finset.sum_eq_single_of_mem lastLane (Finset.mem_univ _) (fun l _ =>
    hl.discard l),hl.last] at hsum
  have hp := force_pair_period B.hor B.ver hs ((N:ℝ)+alpha,leftMark r)
    ((N:ℝ)+alpha,rightMark r) hsum
  exact ⟨r,by simpa only [Prod.mk_sub_mk,sub_self] using hp⟩

theorem forbidden_gap (r : ℝ) (z : ℤ) :
    (D:ℝ) * (rightMark r - leftMark r) ≠ 14*z := by
  unfold rightMark leftMark cutHi cutLo
  have hd := positive_D.ne'
  split
  · rw [mul_sub,mul_div_cancel₀ _ hd,mul_div_cancel₀ _ hd]
    intro eq
    have h : (k:ℝ)+1 = 14*z := by linarith
    have hi : (k:ℤ)+1 = 14*z := by exact_mod_cast h
    unfold k at hi
    omega
  rw [mul_sub,mul_div_cancel₀ _ hd,mul_div_cancel₀ _ hd]
  intro eq
  have h : -(k:ℝ) = 14*z := by linarith
  have hi : -(k:ℤ) = 14*z := by exact_mod_cast h
  unfold k at hi
  omega

/-- Direct obstruction for the specific paperTile, using the integer
period constraint from Proposition 3.1 and the two corner phases. -/
theorem no_full (hc : Covers paperTile Λ) : ¬ Full Λ := by
  intro hf
  obtain ⟨h,hh,hp⟩ := vertical_return hc hf
  obtain ⟨t,ht,hq⟩ := large_vertical hh hp
  obtain ⟨B,_⟩ := make_window hc hf ht hq
  obtain ⟨r,hr⟩ := gap_period hc B
  obtain ⟨z,hz⟩ := proposition31 hc hf hr
  exact forbidden_gap r z hz

/-- Proposition 3.2 as stated. The proof above has already contradicted
its full-periodicity hypothesis, using Proposition 3.1. -/
theorem proposition32 : IrrationalVertical := fun _ hc hf => (no_full hc hf).elim

/-- Corollary 3.3 for the specific region of the manuscript. -/
theorem corollary33 (hc : Covers paperTile Λ) : ¬ FLC Λ :=
  no_flc_of_corners proposition32 hc

end PlanarTiling.CompactMasks
