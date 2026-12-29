import PlanarTiling.Footprint

/-! Two columns whose positive footprints meet in positive
measure must have the same colour in any vertical splitting. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}

def Touch (Ω : Region) (b c : ℝ) : Prop :=
  ∃ᵐ x ∂volume, x-b ∈ foot Ω ∧ x-c ∈ foot Ω

theorem Touch.symm {a b : ℝ} (h : Touch Ω a b) : Touch Ω b a :=
  h.mono fun _ hx => hx.symm

theorem touch_refl (hm : MeasurableSet Ω) (ha : Admissible Ω) (b : ℝ) : Touch Ω b b := by
  have hp : volume ((fun x : ℝ => x-b) ⁻¹' foot Ω) ≠ 0 := by
    rw [(measurePreserving_sub_right volume b).measure_preimage (foot_meas hm).nullMeasurableSet]
    exact (foot_pos hm ha).ne'
  exact (frequently_ae_iff.mpr hp).mono fun _ hx => ⟨hx,hx⟩

theorem vertical_profile (hm : MeasurableSet Ω) (hc : Covers Ω A)
    (hp : ParallelPaint Ω c axis) (k : K) :
    ∃ g : ℝ → ℤ, ∀ᵐ x : ℝ ∂volume, ∀ᵐ y : ℝ ∂volume, paint Ω c k (x,y) = g x := by
  obtain ⟨g,_,_,he⟩ := invariant_profile axis_ne (paint_meas hm hc.1 c k)
    (Shift.lamp_binary _) (fun _ hz => (hp _ hz).mono fun _ hx => hx k)
  refine ⟨fun x => g (-x),?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) he] with x hx
  filter_upwards [hx] with y hy
  simpa only [axis,det,zero_mul,one_mul,zero_sub] using hy

theorem touch_color (hm : MeasurableSet Ω) (hc : Covers Ω A)
    (hp : ParallelPaint Ω c axis) {a b : ↥A} (h : Touch Ω a.val.1 b.val.1) :
    c a = c b := by
  obtain ⟨g,hg⟩ := vertical_profile hm hc hp (c a)
  have he := Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) (paint_pure hc c)
  obtain ⟨x,⟨ha,hb⟩,hx,hx'⟩ := (h.and_eventually (hg.and he)).exists
  obtain ⟨y,hy,hy'⟩ := (((line_hit a.val x).mp ha).and_eventually hx).exists
  have heq : g x = 1 := hy'.symm.trans (paint_iff.mpr ⟨a,rfl,hy⟩)
  obtain ⟨z,hz,hz',hz''⟩ := (((line_hit b.val x).mp hb).and_eventually (hx.and hx')).exists
  have he' : paint Ω c (c b) (x,z) = 1 := paint_iff.mpr ⟨b,rfl,hz⟩
  by_contra hn
  exact one_ne_zero ((hz'.trans heq).symm.trans ((hz''.at_one he').2 _ hn))

end PlanarTiling.Project
