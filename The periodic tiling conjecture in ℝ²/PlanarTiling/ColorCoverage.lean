import PlanarTiling.TrackClasses
import PlanarTiling.MobileLine

/-! Painting a tiling by any countable colouring of its centres.
The basic predicate records coverage of the point by a colour.
At level one this equals multiplicity almost everywhere. -/
noncomputable section
namespace PlanarTiling.Sites
open Set Function Metric Filter Topology MeasureTheory
variable {X : Type*} {l : Filter X} {u : Ultrafilter X} {B : X → Region}
    {A Ω : Region} {m : X → ↥A → Plane}

open Ray Shift
variable {K : Type*} {c : ↥A → K}

def lit (Ω : Region) (c : ↥A → K) (k : K) : Region :=
  {x | ∃ a : ↥A, c a = k ∧ x-a.val ∈ Ω}

def paint (Ω : Region) (c : ↥A → K) (k : K) : Config := lamp (lit Ω c k)

theorem paint_meas (hm : MeasurableSet Ω) (hA : A.Countable) (c : ↥A → K) (k : K) :
    Measurable (paint Ω c k) := by
  classical
  letI := hA.to_subtype
  have he : lit Ω c k = ⋃ a : ↥A, ⋃ (_ : c a = k), (fun x : Plane => x-a.val) ⁻¹' Ω := by
    ext x
    simp [lit]
  have h : MeasurableSet (lit Ω c k) := by
    rw [he]
    exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ =>
      hm.preimage (plane_translate _).measurable
  exact (measurable_const (a := (1:ℤ))).indicator h

theorem paint_pure (hc : Covers Ω A) (c : ↥A → K) :
    ∀ᵐ x ∂volume, Pure (fun k => paint Ω c k x) := by
  filter_upwards [hc.2] with x hx
  obtain ⟨a,⟨ha,hm⟩,hu⟩ := hx
  let p : ↥A := ⟨a,ha⟩
  refine ⟨c p,lamp_on ⟨p,rfl,hm⟩,?_⟩
  intro j hj
  apply lamp_off
  rintro ⟨b,hb,h'⟩
  exact hj (hb.symm.trans (congrArg c (Subtype.ext (hu _ ⟨b.property,h'⟩))))

theorem paint_active (ha : Admissible Ω) (hs : Surjective c) (k : K) :
    ∃ᵐ x ∂volume, paint Ω c k x = 1 := by
  obtain ⟨a,rfl⟩ := hs k
  have hp : volume ((fun x : Plane => x-a.val) ⁻¹' Ω) ≠ 0 := by
    rw [(plane_translate a.val).measure_preimage ha.2.1]
    exact ha.2.2.ne'
  exact (frequently_ae_iff.mpr hp).mono fun x hx => lamp_on ⟨a,rfl,hx⟩

theorem paint_congr {V : Region} (he : V =ᶠ[ae volume] Ω) (hA : A.Countable)
    (c : ↥A → K) : ∀ᵐ x ∂volume, ∀ k, paint V c k x = paint Ω c k x := by
  letI := hA.to_subtype
  filter_upwards [ae_all_iff.mpr fun a : ↥A =>
    (plane_translate a.val).quasiMeasurePreserving.ae he] with x hx k
  have h : x ∈ lit V c k ↔ x ∈ lit Ω c k :=
    exists_congr fun a => and_congr_right fun _ => Iff.of_eq (hx a)
  by_cases hp : x ∈ lit V c k
  · exact (lamp_on hp).trans (lamp_on (h.mp hp)).symm
  exact (lamp_off hp).trans (lamp_off (mt h.mpr hp)).symm

end PlanarTiling.Sites
