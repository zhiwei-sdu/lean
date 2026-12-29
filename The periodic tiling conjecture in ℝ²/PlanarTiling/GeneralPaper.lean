import PlanarTiling.GeneralFixedRegion

/-! # The fixed-region lemma in manuscript notation -/
noncomputable section
namespace PlanarTiling.Paper
open Set Function Shift MeasureTheory
open Average.General
open scoped Pointwise

/-- A finite union of translates of the standard lattice. -/
def cosets (D : Region) : Region := D + (grid : Set Plane)

theorem cosets_period (D : Region) (a : Plane) (ha : a ∈ grid) :
    Period (cosets D) a := by
  intro x
  constructor
  · rintro ⟨z,hz,w,hw,rfl⟩
    exact ⟨z,hz,w+a,grid.add_mem hw ha,(add_assoc _ _ _).symm⟩
  rintro ⟨z,hz,w,hw,he⟩
  exact ⟨z,hz,w-a,grid.sub_mem hw ha,by dsimp only at he ⊢; rw [← add_sub_assoc,he,add_sub_cancel_right]⟩

theorem cosets_locfinite {D : Region} (hD : D.Finite) : LocFinite (cosets D) := by
  rw [cosets,add_comm]
  exact (lattice_locFinite unit_det).add_finite hD

theorem product_on_cosets {D : Region} {b : Config} {s : Finset Plane}
    (hb : support b ⊆ cosets D) (hs : ∀ u ∈ s, u ∈ grid) :
    support (Shift.piece b s Neg.neg) ⊆ cosets D := by
  classical
  induction s using Finset.induction_on with
  | empty => rwa [piece_empty]
  | @insert u s hu ih =>
    rw [piece_insert _ _ hu]
    have h := ih (fun i hi => hs _ (Finset.mem_insert_of_mem hi))
    have hp := cosets_period D (-u) (grid.neg_mem (hs _ (Finset.mem_insert_self _ _)))
    intro x hx
    by_contra hn
    have h₀ : Shift.piece b s Neg.neg x = 0 := notMem_support.mp (fun g => hn (h g))
    have h₁ : Shift.piece b s Neg.neg (x + -u) = 0 :=
      notMem_support.mp (fun g => hn ((hp x).mpr (h g)))
    exact hx (by rw [delta_apply,h₀,h₁,sub_self])

/-- Lemma 7.1 of the manuscript. We extend b by zero from the union
of cosets. With `Neg.neg` the individual differences at x are
b(x) − b(x − u). The target is arbitrary and periodic almost everywhere. -/
theorem lemma71 {E D : Region} {G b : Config} {s : Finset Plane}
    (ha : Admissible E) (hD : D.Finite)
    (hb : Binary b) (hs : support b ⊆ cosets D) (hc : Solves E b G)
    (ht : ∀ a ∈ grid, ∀ᵐ x ∂volume, G (x+a) = G x)
    (hz : ∀ x ∈ cosets D, Shift.piece b s Neg.neg x = 0)
    (hv : ∀ u ∈ s, u ∈ grid) (hnz : ∀ u ∈ s, u ≠ 0) (hsize : 2 ≤ s.card)
    (hi : ∀ u ∈ s, ∀ v ∈ s, v ≠ u → det u v ≠ 0) :
    ∃ g : Config, Binary g ∧ support g ⊆ cosets D ∧ Solves E g G ∧ FullIn grid g := by
  have he : Shift.piece b s Neg.neg = 0 := by
    funext x
    by_cases h : x ∈ cosets D
    · exact hz x h
    exact notMem_support.mp fun g => h (product_on_cosets hs hv g)
  apply fixedRegion ha (cosets_locfinite hD) (cosets_period D) hb hs hc ht he
    (fun u hu => grid.neg_mem (hv u hu)) (fun u hu => neg_ne_zero.mpr (hnz u hu)) hsize
  intro u hu v hw h
  simpa only [det,Prod.fst_neg,Prod.snd_neg,neg_mul_neg] using hi u hu v hw h

end PlanarTiling.Paper
