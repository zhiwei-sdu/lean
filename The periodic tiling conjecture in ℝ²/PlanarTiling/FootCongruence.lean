import PlanarTiling.ObliqueCover

/-! Passing to a measurable representative preserves all the
projection graphs, even after a prescribed change of frame. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}

open scoped Pointwise
open LinearWindow LineMass
variable {C U : Set ℝ} {t a l : ℝ} {e : Change} {v : Plane}
variable {V : Region} {S : Set ℝ}

theorem change_ae (e : Change) (h : V =ᶠ[ae volume] Ω) :
    e '' V =ᶠ[ae volume] e '' Ω := by
  rw [e.image,e.image]
  exact (Change.nulls e.symm).ae h

theorem height_ae (h : V =ᶠ[ae volume] Ω) :
    Strip.height V =ᶠ[ae volume] Strip.height Ω := by
  have ht := Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) h
  filter_upwards [ht] with x hx
  exact measure_congr hx

theorem foot_ae (h : V =ᶠ[ae volume] Ω) : foot V =ᶠ[ae volume] foot Ω := by
  filter_upwards [height_ae h] with x hx
  apply propext
  change Strip.height V x ≠ 0 ↔ Strip.height Ω x ≠ 0
  rw [hx]

theorem touch_ae (h : V =ᶠ[ae volume] Ω) (x y : ℝ) :
    Touch V x y ↔ Touch Ω x y := by
  have hm (a : ℝ) := (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae
    (foot_ae h)
  have ht := (hm x).and (hm y)
  constructor
  · intro he
    exact (he.and_eventually ht).mono fun _ hz =>
      ⟨(Iff.of_eq hz.2.1).mp hz.1.1,(Iff.of_eq hz.2.2).mp hz.1.2⟩
  intro he
  exact (he.and_eventually ht).mono fun _ hz =>
    ⟨(Iff.of_eq hz.2.1).mpr hz.1.1,(Iff.of_eq hz.2.2).mpr hz.1.2⟩

theorem block_ae (h : V =ᶠ[ae volume] Ω) (S T : Set ℝ) :
    Block V S T ↔ Block Ω S T := by simp only [Block,touch_ae h]

theorem isolated_ae (h : V =ᶠ[ae volume] Ω) (S : Set ℝ) (x : ℝ) :
    Isolated V S x ↔ Isolated Ω S x := block_ae h _ _

theorem component_ae (h : V =ᶠ[ae volume] Ω) (S : Set ℝ) :
    component V S = component Ω S := by
  have he : Edge V S = Edge Ω S := by
    funext u v
    simp only [Edge,touch_ae h]
  funext x
  unfold component
  rw [he]

theorem some_ae (h : V =ᶠ[ae volume] Ω) (hs : SomeColumn Ω) : SomeColumn V := by
  obtain ⟨A,hc,b,hi⟩ := hs
  exact ⟨A,hc.congr_tile h,b,(isolated_ae h _ _).mpr hi⟩

theorem uniform_ae (h : V =ᶠ[ae volume] Ω) (hu : UniformHeight V a) : UniformHeight Ω a := by
  refine ⟨hu.1,?_⟩
  filter_upwards [height_ae h,hu.2] with x hx hf
  simp only [foot,mem_setOf_eq,lengthAt,hx] at hf
  exact hf

end PlanarTiling.Project
