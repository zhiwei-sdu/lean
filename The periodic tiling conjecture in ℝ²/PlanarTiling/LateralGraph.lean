import PlanarTiling.LateralSum

/-! A line vertical in the e-frame and nonvertical in the original
frame is the graph of a continuous affine function. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}

open scoped Pointwise
open LinearWindow LineMass
variable {C U : Set ℝ} {t a l : ℝ} {e : Change} {v : Plane}

def transverse (e : Change) : ℝ := (e axis).1

theorem nonvertical (hv : v.1 ≠ 0) (hp : (e v).1 = 0) : transverse e ≠ 0 := by
  have hd : det v axis ≠ 0 := by simpa [axis,det]
  have h := independent_image e.toLinearEquiv hd
  change det (e v) (e axis) ≠ 0 at h
  exact fun hn => h (by simp [det,hp,show (e axis).1 = 0 from hn])

def slant (e : Change) (b x : ℝ) := (b - (e (x,0)).1) / transverse e
def slantSites (e : Change) (B : Region) (b : ℝ) :=
  {x | e (x,slant e b x) ∈ B}

theorem slant_cont (e : Change) (b : ℝ) : Continuous (slant e b) :=
  (continuous_const.sub (e.continuous.comp
    (continuous_id'.prodMk continuous_const)).fst).div_const _

theorem transverse_eval (e : Change) (x y : ℝ) :
    (e (x,y)).1 = (e (x,0)).1 + y * transverse e := by
  have he : ((x,y) : Plane) = (x,0) + y • axis := by simp [axis]
  rw [he,map_add,map_smul,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
  rfl

theorem slant_iff (he : transverse e ≠ 0) :
    (e (x,y)).1 = b ↔ y = slant e b x := by
  rw [transverse_eval,slant,eq_div_iff he]
  constructor <;> intro h <;> linarith

theorem site_iff (he : transverse e ≠ 0) :
    x ∈ slantSites e B b ↔ ∃ y, (b,y) ∈ B ∧ (e.symm (b,y)).1 = x := by
  constructor
  · intro hx
    have hh := (slant_iff (e := e) (x := x) (b := b) he).mpr rfl
    refine ⟨(e (x,slant e b x)).2,?_,?_⟩
    · rwa [← show e (x,slant e b x) = (b,(e (x,slant e b x)).2) from Prod.ext hh rfl]
    rw [← show e (x,slant e b x) = (b,(e (x,slant e b x)).2) from Prod.ext hh rfl,
      e.symm_apply_apply]
  rintro ⟨y,hy,rfl⟩
  have hh : (e.symm (b,y)).2 = slant e b (e.symm (b,y)).1 :=
    (slant_iff he).mp (by rw [Prod.mk.eta,e.apply_symm_apply])
  change e _ ∈ B
  rwa [← hh,Prod.mk.eta,e.apply_symm_apply]

theorem slant_local (hl : LocFinite B) (e : Change) (b : ℝ) :
    LocFinite (slantSites e B b) := by
  intro W hw
  let f := fun z => e (z,slant e b z)
  have hf : Continuous f := e.continuous.comp (continuous_id'.prodMk (slant_cont e b))
  have hk := hl _ (hw.isCompact_closure.image hf).isBounded
  apply (hk.image (fun p => (e.symm p).1)).subset
  intro x hx
  exact ⟨f x,⟨hx.1,mem_image_of_mem _ (subset_closure hx.2)⟩,by simp [f]⟩

theorem slant_repeats (he : transverse e ≠ 0) (hp : (e v).1 = 0)
    (h : Repeats (levels B b) (e v).2) : Repeats (slantSites e B b) |v.1| := by
  have hu : Repeats (slantSites e B b) v.1 := by
    intro x
    rw [site_iff he,site_iff he]
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨y+(e v).2,(h y).mp hy,?_⟩
      rw [show ((b,y+(e v).2) : Plane) = (b,y)+e v by ext <;> simp [hp],map_add,e.symm_apply_apply]
      rfl
    rintro ⟨y,hy,hy'⟩
    refine ⟨y-(e v).2,(h _).mpr (by rw [sub_add_cancel]; exact hy),?_⟩
    rw [show ((b,y-(e v).2) : Plane) = (b,y)-e v by ext <;> simp [hp],map_sub,e.symm_apply_apply,
      Prod.fst_sub,hy',add_sub_cancel_right]
  rcases le_total 0 v.1 with h'|h'
  · rwa [abs_of_nonneg h']
  rw [abs_of_nonpos h']
  exact hu.neg

end PlanarTiling.Project
