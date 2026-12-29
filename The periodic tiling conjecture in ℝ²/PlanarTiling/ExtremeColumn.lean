import PlanarTiling.ColumnSteps

/-! A one-sided component has a first column after choosing
the appropriate orientation. No symmetry assumption on the tile
or its projection is used. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}

open LinearWindow

def Extreme (S : Set ℝ) (b : ℝ) : Prop :=
  b ∈ S ∧ ∃ σ δ : ℝ, |σ| = 1 ∧ 0 < δ ∧ ∀ a ∈ S, a ≠ b → δ ≤ σ*(a-b)

theorem long_all (ha : Admissible Ω) (hc : Covers Ω A) : Long (cols A) := by
  obtain ⟨L,_,he⟩ := relative_dense ha
  have h (x : ℝ) : ∃ b ∈ cols A, |b-x| < L := by
    obtain ⟨p,hp,hh⟩ := he A hc (x,0)
    rw [Prod.dist_eq,max_lt_iff] at hh
    exact ⟨_,⟨p,hp,rfl⟩,by rw [← Real.dist_eq,dist_comm]; exact hh.1⟩
  constructor
  · intro x
    obtain ⟨b,hb,ht⟩ := h (x-L)
    exact ⟨b,hb,by linarith [(abs_lt.mp ht).2]⟩
  intro x
  obtain ⟨b,hb,ht⟩ := h (x+L)
  exact ⟨b,hb,by linarith [(abs_lt.mp ht).1]⟩

theorem Block.proper_local (h : Block Ω (cols A) S) (ha : Admissible Ω)
    (hm : MeasurableSet Ω) (hc : Covers Ω A) (hne : S.Nonempty)
    (hp : S ≠ cols A) : LocFinite (cols A) := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp fun e : cols A ⊆ S => hp (Subset.antisymm h.1 e)
  exact (lemma81 ha hm hc ⟨x,h.1 hx,y,hy,fun e => hy' (h.contains hx e)⟩).1

theorem oriented_below (h : ¬Long S) : ∃ σ L : ℝ, |σ| = 1 ∧ ∀ x ∈ S, L < σ*x := by
  unfold Long at h
  rw [not_and_or] at h
  rcases h with h|h
  · obtain ⟨a,ha⟩ := not_not.mp (mt not_bddBelow_iff.mp h)
    exact ⟨1,a-1,abs_one,fun x hx => by linarith [ha hx]⟩
  obtain ⟨a,ha⟩ := not_not.mp (mt not_bddAbove_iff.mp h)
  exact ⟨-1,-a-1,by norm_num,fun x hx => by linarith [ha hx]⟩

theorem extreme_exists (hl : LocFinite S) (hne : S.Nonempty) (h : ¬ Long S) :
    ∃ b, Extreme S b := by
  obtain ⟨a,ha⟩ := hne
  obtain ⟨σ,L,hs,hb⟩ := oriented_below h
  obtain ⟨b,hb',_,δ,hd,he⟩ := first_atom hl hs ha (hb a ha)
  exact ⟨b,hb',σ,δ,hs,hd,fun z hz hn => he z hz hn (hb _ hz)⟩

theorem Block.extreme (h : Block Ω (cols A) S) (ha : Admissible Ω)
    (hm : MeasurableSet Ω) (hc : Covers Ω A) (hne : S.Nonempty)
    (hn : ¬Long S) : ∃ b, Extreme S b := by
  have hp : S ≠ cols A := fun hh => hn (hh.symm ▸ long_all ha hc)
  exact extreme_exists ((h.proper_local ha hm hc hne hp).mono h.1) hne hn

end PlanarTiling.Project
