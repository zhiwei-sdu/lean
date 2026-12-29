import PlanarTiling.TrackWindow

/-! Compactness of complements in the local matching formulation.
Finite local pattern stability transfers existence and uniqueness
together, including for non-Borel measurable representatives. -/
noncomputable section
namespace PlanarTiling.Sites
open Set Function Metric Filter Topology MeasureTheory
variable {X : Type*} {l : Filter X} {u : Ultrafilter X} {B : X → Region}
    {A Ω : Region} {m : X → ↥A → Plane}

theorem Tracks.covers [l.NeBot] (H : Tracks l A B m) (ha : Admissible Ω)
    (hc : ∀ᶠ n in l, Covers Ω (B n)) : Covers Ω A := by
  refine ⟨(H.finite ha hc).countable,local_to_global ?_⟩
  intro r
  let W := ball (0:Plane) (r:ℝ)
  obtain ⟨s,hs,he⟩ := H.window ha hc W isBounded_ball
  have hm : NullMeasurableSet W volume := isOpen_ball.nullMeasurableSet
  have hF : volume W ≠ ⊤ := measure_ball_ne_top
  have h := finite_law plane_translate (Ω := fun _ : ↥s => Ω) (fun _ => ha.2.1)
    hm hF (a := fun a => a.val.val) (b := fun n a => m n a.val)
    (fun a => H.near a.val) (fun t => ∃! j, j ∈ t) he
  filter_upwards [h] with x hx hx'
  obtain ⟨a,ha',hu⟩ := hx hx'
  refine ⟨a.val.val,⟨a.val.property,ha'⟩,?_⟩
  rintro b ⟨hb,hb'⟩
  let c : ↥s := ⟨⟨b,hb⟩,hs x hx' ⟨b,hb⟩ hb'⟩
  exact congrArg (fun v : ↥s => v.val.val) (hu c hb')

theorem compact_tilings (ha : Admissible Ω)
    (hc : ∀ᶠ n in (u : Filter X), Covers Ω (B n)) :
    Covers Ω (limit (u : Filter X) B) ∧ ∃ m, Tracks (u : Filter X) (limit (u : Filter X) B) B m := by
  obtain ⟨m,hm⟩ := limit_tracks ha hc
  exact ⟨hm.covers ha hc,m,hm⟩

end PlanarTiling.Sites
