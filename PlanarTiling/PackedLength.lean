import PlanarTiling.ColumnResidues

/-! Measure the portion of one period hit by a packing. Counting
over all copies gives the section length times the number of
residue classes. This applies unchanged to reflected heights. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}
variable {Z : Set ℝ} {t : ℝ} {I : Type*} {d₀ : I → ℝ}

def Pack (U : Set ℝ) (w : I → ℝ) : Prop :=
  ∀ᵐ y ∂volume, ∀ i j, y-w i ∈ U → y-w j ∈ U → i = j

def occupied (U : Set ℝ) (d₀ : I → ℝ) (t : ℝ) : Set ℝ :=
  {y ∈ Ico 0 t | ∃ j, y-liftZ d₀ t j ∈ U}

theorem occupied_union (U : Set ℝ) (d₀ : I → ℝ) (t : ℝ) :
    occupied U d₀ t = ⋃ j : I × ℤ, Strip.window U t (d₀ j.1) j.2 := by
  ext y
  simp only [occupied,mem_setOf_eq,mem_iUnion,Strip.window,mem_inter_iff,mem_preimage,
    liftZ,exists_and_left]

theorem occupied_meas [Countable I] (hm : MeasurableSet U) (d₀ : I → ℝ) (t : ℝ) :
    MeasurableSet (occupied U d₀ t) := by
  rw [occupied_union]
  exact MeasurableSet.iUnion fun _ => Strip.window_meas hm _ _ _

theorem Pack.size [Fintype I] (hp : Pack U (liftZ d₀ t))
    (hm : MeasurableSet U) (ht : 0 < t) :
    volume (occupied U d₀ t) = Fintype.card I • volume U := by
  let W := fun j : I × ℤ => Strip.window U t (d₀ j.1) j.2
  have hd : Pairwise (AEDisjoint volume on W) := by
    intro i j hne
    apply measure_mono_null _ (ae_iff.mp hp)
    rintro y ⟨hy,hz⟩ hu
    exact hne (hu i j hy.2 hz.2)
  rw [occupied_union,measure_iUnion₀ hd (fun _ => (Strip.window_meas hm _ _ _).nullMeasurableSet)]
  unfold W
  rw [ENNReal.tsum_prod (f := fun i n => volume (Strip.window U t (d₀ i) n))]
  simp only [Strip.windows hm ht,tsum_fintype,Finset.sum_const,Finset.card_univ]

theorem Sections.pack (h : Sections U Z) {w : I → ℝ} (hi : Injective w)
    (hw : ∀ i, w i ∈ Z) : Pack U w := by
  filter_upwards [h] with y hy i j h₁ h₂
  exact hi (hy.unique ⟨hw i,h₁⟩ ⟨hw j,h₂⟩)

theorem Sections.size [Fintype I] (h : Sections U Z) (hm : MeasurableSet U)
    (ht : 0 < t) (hi : Injective (liftZ d₀ t)) (he : range (liftZ d₀ t) = Z) :
    Fintype.card I • volume U = ENNReal.ofReal t := by
  have hp := h.pack hi (fun i => he ▸ mem_range_self i)
  have eq : occupied U d₀ t =ᶠ[ae volume] Ico 0 t := by
    filter_upwards [h] with y hy
    apply propext
    refine ⟨fun h' => h'.1,fun h' => ⟨h',?_⟩⟩
    obtain ⟨z,⟨hz,ha⟩,_⟩ := hy
    obtain ⟨j,rfl⟩ := he.symm ▸ hz
    exact ⟨j,ha⟩
  rw [← hp.size hm ht,measure_congr eq,Real.volume_Ico,sub_zero]

end PlanarTiling.Project
