import PlanarTiling.LateralGraph

/-! Geometry of the oblique strip. In the initial coordinates all
vertical sections of its target are translates of a single set. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}

open scoped Pointwise
open LinearWindow LineMass
variable {C U : Set ℝ} {t a l : ℝ} {e : Change} {v : Plane}

def crossSet (Ω : Region) (e : Change) := {z : ℝ | z * transverse e ∈ foot (e '' Ω)}

theorem cross_meas (hm : MeasurableSet Ω) (e : Change) :
    MeasurableSet (crossSet Ω e) :=
  (foot_meas (measurable_change hm e)).preimage (measurable_id.mul_const _)

theorem in_cross (he : transverse e ≠ 0) :
    y ∈ pushed (crossSet Ω e) (slant e b x) ↔ (e (x,y)).1 ∈ band (e '' Ω) {b} := by
  have heq : (y - slant e b x) * transverse e = (e (x,y)).1 - b := by
    rw [slant,sub_mul,div_mul_cancel₀ _ he,transverse_eval e x y]
    ring
  change (y - slant e b x) * transverse e ∈ foot (e '' Ω) ↔ _
  simp only [heq,band,mem_setOf_eq,mem_singleton_iff,exists_eq_left]

theorem inverse_site (he : transverse e ≠ 0) (h : p.1 = b) :
    e ((e.symm p).1,slant e b (e.symm p).1) = p := by
  have hy : (e.symm p).2 = slant e b (e.symm p).1 :=
    (slant_iff he).mp (by rw [Prod.mk.eta,e.apply_symm_apply,h])
  rw [← hy,Prod.mk.eta,e.apply_symm_apply]

theorem shifted_mem (e : Change) (p q : Plane) :
    e p - e q ∈ e '' Ω ↔ p - q ∈ Ω := by
  rw [← map_sub,e.image,mem_preimage,e.symm_apply_apply]

theorem oblique_partition (hm : MeasurableSet Ω) (he : transverse e ≠ 0)
    (hc : Covers (e '' Ω) B) (hi : Isolated (e '' Ω) (cols B) b) :
    ∀ᵐ x ∂volume, GraphCover Ω (slantSites e B b) (slant e b) x
      (pushed (crossSet Ω e) (slant e b x)) := by
  have h := e.nulls.ae (typical_ae (measurable_change hm e) hc)
  have h' := Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) h
  filter_upwards [h'] with x hx
  filter_upwards [hx] with y hy
  obtain ⟨p,⟨hp,hp'⟩,hu⟩ := hy.2.2
  have hsite (z : ℝ) (hz : z ∈ slantSites e B b) (hz' : (x,y) - (z,slant e b z) ∈ Ω) :
      e (z,slant e b z) = p :=
    hu _ ⟨hz,(shifted_mem _ _ _).mpr hz'⟩
  constructor
  · rw [in_cross he,hy.band_iff hi hp hp']
    constructor
    · intro hb
      have hf := inverse_site he (p := p) hb
      refine ⟨(e.symm p).1,show e _ ∈ B from by rwa [hf],?_⟩
      rwa [← shifted_mem e,hf]
    rintro ⟨z,hz,hz'⟩
    rw [← hsite z hz hz']
    exact (slant_iff he).mpr rfl
  intro z hz w hw hz' hw'
  exact congrArg Prod.fst (e.injective ((hsite z hz hz').trans (hsite w hw hw').symm))

theorem oblique_total (ha : Admissible Ω) (hm : MeasurableSet Ω)
    (he : transverse e ≠ 0) (hc : Covers (e '' Ω) B) (hi : Isolated (e '' Ω) (cols B) b) :
    Constant (lengthAt Ω) (light (slantSites e B b)) (volume.real (crossSet Ω e)) := by
  filter_upwards [oblique_partition hm he hc hi] with x hx
  exact (hx.total ha hm (slant_local (hc.locFinite (e.admissible ha)) e b)).trans
    (push_real (cross_meas hm e) _)

end PlanarTiling.Project
