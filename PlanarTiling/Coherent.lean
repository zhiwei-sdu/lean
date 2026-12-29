import PlanarTiling.ColumnTags

/-! Almost every point can be tested by its abscissa alone.
A label constant on the edges of the projection graph is
vertically invariant as a coverage. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}

def Coherent (Ω : Region) (c : ↥A → K) : Prop :=
  ∀ a b, Touch Ω a.val.1 b.val.1 → c a = c b

def Regular (Ω A : Region) (x : ℝ) : Prop :=
  ∀ a b : ↥A, x-a.val.1 ∈ foot Ω → x-b.val.1 ∈ foot Ω → Touch Ω a.val.1 b.val.1

theorem regular_ae (hA : A.Countable) (Ω : Region) :
    ∀ᵐ x ∂volume, Regular Ω A x := by
  letI := hA.to_subtype
  unfold Regular
  refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
  by_cases h : Touch Ω a.val.1 b.val.1
  · exact Eventually.of_forall fun _ _ _ => h
  exact (not_frequently.mp h).mono fun _ hn ha hb => (hn ⟨ha,hb⟩).elim

theorem hits_plane (hm : MeasurableSet Ω) (a : Plane) :
    ∀ᵐ p : Plane ∂volume, p-a ∈ Ω → p.1-a.1 ∈ foot Ω := by
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae _).mpr (hits_foot Ω a)
  simp only [imp_iff_not_or]
  exact (hm.preimage (plane_translate a).measurable).compl.union
    ((foot_meas hm).preimage (measurable_fst.sub_const a.1))

def Typical (Ω A : Region) (p : Plane) : Prop :=
  Regular Ω A p.1 ∧ (∀ a : ↥A, p-a.val ∈ Ω → p.1-a.val.1 ∈ foot Ω) ∧
    ∃! a : Plane, a ∈ A ∧ p-a ∈ Ω

theorem typical_ae (hm : MeasurableSet Ω) (hc : Covers Ω A) :
    ∀ᵐ p ∂volume, Typical Ω A p := by
  letI := hc.1.to_subtype
  have h : Measure.QuasiMeasurePreserving Prod.fst (volume : Measure Plane) volume :=
    Measure.quasiMeasurePreserving_fst
  exact (h.ae (regular_ae hc.1 Ω)).and ((ae_all_iff.mpr fun a : ↥A =>
    hits_plane hm a.val).and hc.2)

theorem Typical.paints (hp : Typical Ω A p) (h : Coherent Ω c) (k : K) :
    p ∈ lit Ω c k ↔ ∃ a : ↥A, c a = k ∧ p.1-a.val.1 ∈ foot Ω := by
  constructor
  · rintro ⟨a,ha,hb⟩
    exact ⟨a,ha,hp.2.1 a hb⟩
  rintro ⟨a,rfl,ha⟩
  obtain ⟨b,⟨hb,hb'⟩,_⟩ := hp.2.2
  let q : ↥A := ⟨b,hb⟩
  exact ⟨q,h _ _ (hp.1 q a (hp.2.1 q hb') ha),hb'⟩

theorem coherent_iff (hm : MeasurableSet Ω) (hc : Covers Ω A) :
    Coherent Ω c ↔ ParallelPaint Ω c axis := by
  refine ⟨?_,fun h _ _ => touch_color hm hc h⟩
  intro h z hz
  have ht := typical_ae hm hc
  filter_upwards [ht,(plane_translate (-z)).quasiMeasurePreserving.ae ht] with p hp hq k
  rw [sub_neg_eq_add] at hq
  have he : p ∈ lit Ω c k ↔ p+z ∈ lit Ω c k := by
    rw [hp.paints h,hq.paints h,Prod.fst_add,(axis_zero _).mp hz,add_zero]
  by_cases hh : p ∈ lit Ω c k
  · exact (Shift.lamp_on hh).trans (Shift.lamp_on (he.mp hh)).symm
  exact (Shift.lamp_off hh).trans (Shift.lamp_off (mt he.mpr hh)).symm

end PlanarTiling.Project
