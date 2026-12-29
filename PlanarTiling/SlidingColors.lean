import PlanarTiling.Radial
import PlanarTiling.Indexed

/-! Independently sliding colour classes along their common
invariant direction preserves the indexed tiling law. -/
noncomputable section
namespace PlanarTiling.Sites
open Set Function Metric Filter Topology MeasureTheory
variable {X : Type*} {l : Filter X} {u : Ultrafilter X} {B : X → Region}
    {A Ω : Region} {m : X → ↥A → Plane}

open Shift Ray
variable {K J : Type*} {c : ↥A → K} {d : Plane}

theorem paint_iff {k : K} {x : Plane} :
    paint Ω c k x = 1 ↔ ∃ a : ↥A, c a = k ∧ x - a.val ∈ Ω := by
  constructor
  · intro hx
    by_contra hn
    exact one_ne_zero (hx.symm.trans (lamp_off hn))
  exact fun h => lamp_on h

theorem ParallelPaint.lights (H : ParallelPaint Ω c d) {z} (hz : det d z = 0) :
    ∀ᵐ x ∂volume, ∀ k, x ∈ lit Ω c k ↔ x+z ∈ lit Ω c k := by
  filter_upwards [H z hz] with x hx k
  exact paint_iff.symm.trans ((iff_of_eq (congrArg (· = (1:ℤ)) (hx k))).trans paint_iff)

theorem ParallelPaint.recolor (H : ParallelPaint Ω c d) (f : K → J) :
    ParallelPaint Ω (f ∘ c) d := by
  intro z hz
  filter_upwards [H.lights hz] with x hx j
  have he (y) : y ∈ lit Ω (f ∘ c) j ↔ ∃ k, f k = j ∧ y ∈ lit Ω c k := by
    constructor
    · rintro ⟨a,ha,hb⟩
      exact ⟨c a,ha,a,rfl,hb⟩
    rintro ⟨k,hk,a,rfl,hb⟩
    exact ⟨a,hk,hb⟩
  have eq : x ∈ lit Ω (f ∘ c) j ↔ x+z ∈ lit Ω (f ∘ c) j :=
    (he _).trans ((exists_congr fun k => and_congr_right fun _ => hx k).trans (he _).symm)
  by_cases hp : x ∈ lit Ω (f ∘ c) j
  · exact (lamp_on hp).trans (lamp_on (eq.mp hp)).symm
  exact (lamp_off hp).trans (lamp_off (mt eq.mpr hp)).symm

theorem ParallelPaint.slide [Countable K] (H : ParallelPaint Ω c d)
    (hc : Covers Ω A) (w : K → Plane) (hw : ∀ k, det d (w k) = 0) :
    Indexed Ω (fun a : ↥A => a.val + w (c a)) := by
  have hl (k : K) : ∀ᵐ x ∂volume, x - w k ∈ lit Ω c k ↔ x ∈ lit Ω c k := by
    filter_upwards [(plane_translate (w k)).quasiMeasurePreserving.ae (H.lights (hw k))]
      with x hx
    simpa only [sub_add_cancel] using hx k
  filter_upwards [hc.2,ae_all_iff.mpr hl,ae_all_iff.mpr fun k =>
    (plane_translate (w k)).quasiMeasurePreserving.ae hc.2] with x hx he hu
  obtain ⟨a,⟨ha,ha'⟩,ha''⟩ := hx
  let p : ↥A := ⟨a,ha⟩
  obtain ⟨b,hb,hb'⟩ := (he (c p)).mpr ⟨p,rfl,ha'⟩
  refine ⟨b,by change x-(b.val+w (c b)) ∈ Ω; rw [hb,add_comm b.val,← sub_sub]; exact hb',?_⟩
  intro g hg
  rw [add_comm g.val,← sub_sub] at hg
  obtain ⟨r,hr,hr'⟩ := (he (c g)).mp ⟨g,rfl,hg⟩
  have hrp : r = p := Subtype.ext (ha'' _ ⟨r.property,hr'⟩)
  rw [hrp] at hr
  rw [← hr] at hg
  exact Subtype.ext ((hu (c p)).unique ⟨g.property,hg⟩ ⟨b.property,hb'⟩)

end PlanarTiling.Sites
