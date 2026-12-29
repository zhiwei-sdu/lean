import PlanarTiling.Displacement

/-! Differences can be anchored at zero. Distinct colours cannot
contain centres on the same line parallel to their invariance. -/
noncomputable section
namespace PlanarTiling.Sites
open Set Function Metric Filter Topology MeasureTheory
variable {X : Type*} {l : Filter X} {u : Ultrafilter X} {B : X → Region}
    {A Ω : Region} {m : X → ↥A → Plane}

open Ray Shift
variable {p q d : Plane} {K : Type*} {c : ↥A → K}

def attainable (Ω : Region) : Region := {p | ∃ A, Covers Ω A ∧ 0 ∈ A ∧ p ∈ A}

theorem _root_.PlanarTiling.Covers.recenter (hc : Covers Ω A) (a : Plane) :
    Covers Ω ((fun x => x-a) '' A) := by
  refine ⟨hc.1.image _,?_⟩
  filter_upwards [(plane_translate (-a)).quasiMeasurePreserving.ae hc.2] with x hx
  rw [sub_neg_eq_add] at hx
  obtain ⟨b,⟨hb,he⟩,hu⟩ := hx
  refine ⟨b-a,⟨⟨b,hb,rfl⟩,by rwa [show x-(b-a) = x+a-b by abel]⟩,?_⟩
  rintro _ ⟨⟨z,hz,rfl⟩,hh⟩
  rw [show x-(z-a) = x+a-z by abel] at hh
  exact congrArg (fun w => w-a) (hu _ ⟨hz,hh⟩)

theorem difference_mem (hc : Covers Ω A) (hp : p ∈ A) (hq : q ∈ A) :
    p-q ∈ attainable Ω :=
  ⟨_,hc.recenter q,⟨q,hq,sub_self _⟩,p,hp,rfl⟩

theorem ParallelPaint.same (H : ParallelPaint Ω c d) (ha : Admissible Ω)
    (hc : Covers Ω A) (a b : ↥A) (he : det d (b.val-a.val) = 0) : c a = c b := by
  let z := b.val-a.val
  have hp : volume ((fun x : Plane => x-a.val) ⁻¹' Ω) ≠ 0 := by
    rw [(plane_translate a.val).measure_preimage ha.2.1]
    exact ha.2.2.ne'
  obtain ⟨x,hx,h₁,h₂⟩ := ((frequently_ae_iff.mpr hp).and_eventually
    ((H z he).and ((plane_translate (-z)).quasiMeasurePreserving.ae (paint_pure hc c)))).exists
  rw [sub_neg_eq_add] at h₂
  have h₃ : paint Ω c (c a) (x+z) = 1 :=
    (h₁ (c a)).symm.trans (lamp_on ⟨a,rfl,hx⟩)
  have h₄ : paint Ω c (c b) (x+z) = 1 :=
    lamp_on ⟨b,rfl,by rw [show x+z-b.val = x-a.val by unfold z; abel]; exact hx⟩
  by_contra hn
  exact one_ne_zero (h₃.symm.trans ((h₂.at_one h₄).2 _ hn))

end PlanarTiling.Sites
