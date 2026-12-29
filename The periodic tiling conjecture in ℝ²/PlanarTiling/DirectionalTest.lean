import PlanarTiling.TraceTest

/-! In a direction with at most one large component, either all
relative displacements project to zero or the chosen operator
detects only the unique large component. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}

open scoped Pointwise
variable {D : Set ℝ} {X : Type} {C : X → Region} {u : Ultrafilter X} {l : Filter X}
  {m : X → ↥A → Plane} {f : Plane → K} {g : X → Plane → K}
variable {n : ℕ} {w : Plane → Fin n}
open Shift
variable {k : K} {r s : X → Plane} {P : Pol}
variable {e : Change} {t : ℝ}
variable {G : Type} [AddCommGroup G] {π : Plane →+ G}

def Handles (Ω : Region) (P : Pol) (π : Plane →+ G) : Prop :=
  ∀ d, Splits Ω d → (∀ z, det d z = 0 → π z = 0) ∨
    ∃ (e : Change) (t : ℝ), (e d).1 = 0 ∧ ColumnPeriod (e '' Ω) t ∧
      delta (e.symm (0,t)) ∣ P

theorem Handles.paired [l.NeBot] (h : Handles Ω P π) (ha : Admissible Ω)
    (hm : MeasurableSet Ω) (hn : NoTwo Ω) (H : Tracks l A C m)
    (hc : ∀ n, Covers Ω (C n)) (he : Clean l m) (f : Plane → Unit) :
    Paired P π l m f () := by
  have hc' : ∀ᶠ n in l, Covers Ω (C n) := Eventually.of_forall hc
  have hA := H.covers ha hc'
  obtain ⟨d,hd,hp,ht⟩ := limiting_displacements H ha hc' he
  intro r s hr hs
  obtain ⟨a,_,h₁⟩ := trace_nonempty hr
  obtain ⟨b,_,h₂⟩ := trace_nonempty hs
  by_cases hm' : Mixed (color l m)
  · rcases h d (split_of_mixed hA hd hp hm') with hv|⟨e,t,hv,hT,hD⟩
    · filter_upwards [ht a b,h₁,h₂] with n hh hi hj
      rw [hi,hj] at hh
      exact sub_eq_zero.mp ((map_sub π _ _).symm.trans (hv _ hh))
    have hg : Coherent (e '' Ω) (color l m ∘ pullSite e A) := by
      apply (coherent_iff (measurable_change hm e) (Change.covers e hA)).mpr
      intro z hz
      exact rotate_paint e hd hp z
        (by rw [det,hv,(axis_zero _).mp hz,zero_mul,mul_zero,sub_zero])
    have hu := separate_of_one (Change.admissible e ha) (measurable_change hm e)
      (Change.covers e hA) (hn e _ (Change.covers e hA)) (fun z => f (e.symm z))
    exact (matching_traces ha hm hA hT hD (fun _ _ _ => Subsingleton.elim _ _) hg hu hr hs).mono
      fun _ hx => congrArg π hx
  have h' : color l m a = color l m b := by_contra fun hx => hm' ⟨a,b,hx⟩
  filter_upwards [color_eq.mp h',h₁,h₂] with n hx hi hj
  exact congrArg π (hi.symm.trans (hx.trans hj))

theorem Handles.images (h : Handles Ω P π) (ha : Admissible Ω)
    (hm : MeasurableSet Ω) (hn : NoTwo Ω) (hc : Covers Ω A) :
    LocalImages π (support (act P (lamp A))) := by
  have he : tagSet A (fun _ => ()) () = A := by ext; simp [tagSet]
  rw [← he]
  apply images_of_traces ha hc (V := fun _ _ => True) (fun _ => trivial)
  intro Y u C g hc' _ m f H _
  exact h.paired ha hm hn H hc' (clean_ultra u m) f

end PlanarTiling.Project
