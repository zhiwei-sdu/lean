import PlanarTiling.CompactOrbit
import PlanarTiling.GraphPeriods

/-!
# Proposition 3.1 and its consequences

Short vertical periods are differences of two tall periods. This
removes the restriction on the height of the counting window.
-/
noncomputable section
namespace PlanarTiling.CompactMasks
open Set IntegerLevel
variable {Λ : Region} {h : ℝ}

/-- A count uniform in both masks, for an arbitrary positive vertical period. -/
theorem counts_of_cover (hc : Covers paperTile Λ) (hf : Full Λ)
    (hh : 0 < h) (hp : Period Λ (0,h)) :
    ∃ m : SeqZ, ∀ n, (maskAt S₀ m n : ℝ) = D*h ∧ (maskAt S₁ m n : ℝ) = D*h := by
  obtain ⟨t,ht,hq⟩ := large_vertical hh hp
  have hq' : Period Λ (0,t+h) := by simpa using hq.add hp
  obtain ⟨B,eB⟩ := make_window hc hf ht hq
  obtain ⟨C,eC⟩ := make_window hc hf (show 2 < t+h by linarith) hq'
  have H (u : Bool) (n : ℕ) :
      (maskAt (indices u) (fun i => C.seq i - B.seq i) n:ℝ) = D*h := by
    rw [mask_sub,C.on_orbit hc,B.on_orbit hc,Int.cast_sub,
      C.level_eq hc,B.level_eq hc,eC,eB]
    ring
  exact ⟨fun i => C.seq i - B.seq i,fun n => ⟨H false n,H true n⟩⟩

private theorem positive_period (hc : Covers paperTile Λ) (hf : Full Λ)
    (hh : 0 < h) (hp : Period Λ (0,h)) : ∃ z : ℤ, (D:ℝ)*h = 14*z := by
  obtain ⟨m,hm⟩ := counts_of_cover hc hf hh hp
  obtain ⟨z,hz⟩ := integerLevel m (maskAt S₀ m 0)
    (fun n => by exact_mod_cast ((hm n).1.trans (hm 0).1.symm))
    (fun n => by exact_mod_cast ((hm n).2.trans (hm 0).1.symm))
  refine ⟨z,(hm 0).1.symm.trans ?_⟩
  exact_mod_cast hz

/-- Proposition 3.1 (`prop:endpoints`), including zero and negative periods. -/
theorem proposition31 (hc : Covers paperTile Λ) (hf : Full Λ)
    (hp : Period Λ (0,h)) : ∃ z : ℤ, (D:ℝ)*h = 14*z := by
  rcases lt_trichotomy 0 h with hh|hh|hh
  · exact positive_period hc hf hh hp
  · exact ⟨0,by simp [← hh]⟩
  have hn : Period Λ (0,-h) := by simpa using hp.neg
  obtain ⟨z,hz⟩ := positive_period hc hf (neg_pos.mpr hh) hn
  exact ⟨-z,by push_cast; linarith⟩

theorem rational_vertical (hc : Covers paperTile Λ) (hf : Full Λ)
    (hp : Period Λ (0,h)) : ∃ q : ℚ, h = (q:ℝ) := by
  obtain ⟨z,hz⟩ := proposition31 hc hf hp
  refine ⟨(14:ℚ)*z / D,?_⟩
  push_cast
  rw [eq_div_iff positive_D.ne',mul_comm]
  exact hz

/-- Precisely the assertion of Proposition 3.2, recorded as a predicate. -/
def IrrationalVertical : Prop :=
  ∀ A, Covers paperTile A → Full A → ∃ h : ℝ, (∀ q : ℚ, h ≠ (q:ℝ)) ∧ Period A (0,h)

/-- The conclusion of Corollary 3.3, conditional on the corner argument. -/
theorem no_flc_of_corners (hcorner : IrrationalVertical) (hc : Covers paperTile Λ) :
    ¬ FLC Λ := by
  intro hl
  obtain ⟨A,hA,hf⟩ := periodize_flc paper_admissible hc hl
  obtain ⟨v,hv,hp⟩ := hcorner A hA hf
  obtain ⟨q,hq⟩ := rational_vertical hA hf hp
  exact hv q hq

/-- This implication isolates the two outstanding geometric claims
for the specific 420-rectangle witness. Neither is assumed by Theorem 1. -/
theorem witness_of_cover_and_corners (exists_cover : ∃ A, Covers paperTile A)
    (hcorner : IrrationalVertical) :
    RectangleUnion paperTile ∧ Tile paperTile ∧
      ∀ A, Covers paperTile A → ¬ Full A := by
  refine ⟨geometry.1,⟨paper_admissible,exists_cover⟩,?_⟩
  intro A hA hf
  exact no_flc_of_corners hcorner hA (full_flc (hA.locFinite paper_admissible) hf)

end PlanarTiling.CompactMasks
