import PlanarTiling.DirectionalTest

/-! A finite product of nonvertical steps handles all directions
for the horizontal image. A single vertical factor then handles
the identity map. -/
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

def horizontal : Plane →+ ℝ := AddMonoidHom.fst ℝ ℝ

theorem select_direction (ha : Admissible Ω) (hm : MeasurableSet Ω)
    (hd : d.1 ≠ 0) : ∃ v : Plane, v.1 ≠ 0 ∧
      ∃ (e : Change) (t : ℝ), (e d).1 = 0 ∧ ColumnPeriod (e '' Ω) t ∧ v = e.symm (0,t) := by
  have hd' : d ≠ 0 := fun he => hd (he ▸ rfl)
  obtain ⟨e,he⟩ := vertical_change hd'
  obtain ⟨t,ht⟩ := column_period (Change.admissible e ha) (measurable_change hm e)
  refine ⟨t • d,?_,e,t,by rw [he],ht,?_⟩
  · exact mul_ne_zero ht.1.ne' hd
  apply e.injective
  rw [map_smul,he,e.apply_symm_apply]
  ext <;> simp

theorem vertical_direction (hd : d ≠ 0) (hd' : d.1 = 0) (hz : det d p = 0) :
    horizontal p = 0 := by
  obtain ⟨c,rfl⟩ := PlanarTiling.parallel hd hz
  change c*d.1 = 0
  rw [hd',mul_zero]

theorem direction_factors (ha : Admissible Ω) (hm : MeasurableSet Ω) :
    ∃ (s : Finset Plane) (v : Plane → Plane), (∀ i ∈ s, (v i).1 ≠ 0) ∧
      Handles Ω (differences s v) horizontal := by
  classical
  obtain ⟨D,hD,h⟩ := finite_split ha
  let s := D.filter fun a => a.1 ≠ 0
  choose! v hv hv' using fun i : Plane => fun hi : i ∈ s =>
    select_direction ha hm (Finset.mem_filter.mp hi).2
  refine ⟨s,v,hv,?_⟩
  intro d hd
  by_cases hz : d.1 = 0
  · exact Or.inl (fun _ h' => vertical_direction hd.1 hz h')
  obtain ⟨a,ha',he⟩ := h d hd
  obtain ⟨c,rfl⟩ := PlanarTiling.parallel (hD a ha') he
  have hs : a ∈ s := Finset.mem_filter.mpr ⟨ha',fun h' => hz
    (show c*a.1 = 0 by rw [h',mul_zero])⟩
  obtain ⟨e,t,h₁,h₂,h₃⟩ := hv' a hs
  refine Or.inr ⟨e,t,?_,h₂,?_⟩
  · rw [map_smul,Prod.smul_fst,h₁,smul_zero]
  rw [← h₃]
  exact Finset.dvd_prod_of_mem (fun i => delta (v i)) hs

theorem Handles.with_vertical (h : Handles Ω P horizontal) (ht : ColumnPeriod Ω t) :
    Handles Ω (delta (0,t) * P) (AddMonoidHom.id Plane) := by
  intro d hd
  rcases h d hd with hv|⟨e,a,h₁,h₂,h₃⟩
  · let e : Change := ContinuousLinearEquiv.refl ℝ Plane
    have he : e '' Ω = Ω := image_id _
    exact Or.inr ⟨e,t,hv d (det_self _),by rwa [he],dvd_mul_right _ _⟩
  exact Or.inr ⟨e,a,h₁,h₂,dvd_mul_of_dvd_right h₃ _⟩

end PlanarTiling.Project
