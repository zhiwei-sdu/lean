import PlanarTiling.SegmentMeasure
import PlanarTiling.UncutTiling

/-! The two measures in (3.1). Convolution is the pushforward under addition
of the product measure. The counting measure counts quotient points once. -/
noncomputable section
namespace PlanarTiling.Splice
open Set MeasureTheory Function Corner Masks Cycle
variable {Λ : Region} {u v : Plane} {ι κ : Type}

def convolve {G : Type} [MeasurableSpace G] [Add G] (μ ν : Measure G) : Measure G :=
  (μ.prod ν).map (fun z => z.1 + z.2)

abbrev Centres (Λ : Region) (u v : Plane) := ↥(proj u v '' Λ)
abbrev Indices (Λ : Region) (u v : Plane) (t : Bool) := Centres Λ u v × Col t

def centreMeasure (Λ : Region) (u v : Plane) : Measure (Tor u v) :=
  Measure.sum fun c : Centres Λ u v => Measure.dirac c.val

def basePoint (t : Bool) (n : Col t) : Plane := (n.val,0)

def band (t : Bool) (n : Col t) := sectionBand t n.val

def columnMeasure (u v : Plane) (t : Bool) : Measure (Tor u v) :=
  verticalMeasure u v (basePoint t) (band t)

def planarColumns (t : Bool) : Measure Plane :=
  Measure.sum fun n : Col t => (Measure.dirac (n.val:ℝ)).prod (volume.restrict (band t n))

theorem columnMeasure_eq (u v : Plane) (t : Bool) :
    columnMeasure u v t = (planarColumns t).map (proj u v) := by
  rw [planarColumns,Measure.map_sum (projection_measurable u v).aemeasurable]
  unfold columnMeasure verticalMeasure
  refine congrArg Measure.sum (funext fun n => ?_)
  rw [Measure.dirac_prod,Measure.map_map (projection_measurable u v)
    (show Measurable (Prod.mk (n.val:ℝ) : ℝ → Plane) from measurable_const.prodMk measurable_id)]
  have e : lineMap u v (basePoint t n) = proj u v ∘ Prod.mk (n.val:ℝ) := by
    funext y
    simp [lineMap,basePoint,vertical,Prod.mk_add_mk]
  rw [e]

def repCentre (c : Centres Λ u v) : Plane := Classical.choose c.property

theorem repCentre_spec (c : Centres Λ u v) :
    repCentre c ∈ Λ ∧ proj u v (repCentre c) = c.val := Classical.choose_spec c.property

def anchor (t : Bool) (i : Indices Λ u v t) : Plane := repCentre i.1 + basePoint t i.2

def stripBand (t : Bool) (i : Indices Λ u v t) : Set ℝ := band t i.2

theorem stripBand_measurable (t : Bool) (i : Indices Λ u v t) :
    MeasurableSet (stripBand t i) := measurableSet_Ico.union measurableSet_Ico

theorem convolve_columns (Λ : Region) (u v : Plane) (t : Bool) :
    convolve (centreMeasure Λ u v) (columnMeasure u v t) =
      verticalMeasure u v (anchor (Λ := Λ) (u := u) (v := v) t) (stripBand t) := by
  unfold convolve centreMeasure columnMeasure verticalMeasure
  rw [Measure.prod_sum,Measure.map_sum measurable_add.aemeasurable]
  refine congrArg Measure.sum (funext fun i => ?_)
  rw [Measure.dirac_prod,Measure.map_map measurable_add
    (show Measurable (Prod.mk i.1.val : Tor u v → Tor u v × Tor u v) from
      measurable_const.prodMk measurable_id),
    Measure.map_map (measurable_add.comp (show Measurable (Prod.mk i.1.val : Tor u v →
      Tor u v × Tor u v) from measurable_const.prodMk measurable_id)) (lineMap_measurable ..)]
  have h : (fun z : Tor u v × Tor u v => z.1+z.2) ∘ Prod.mk i.1.val ∘
      lineMap u v (basePoint t i.2) = lineMap u v (anchor t i) := by
    funext y
    simp only [comp_apply,lineMap,vertical,anchor,add_assoc,map_add,(repCentre_spec i.1).2]
  rw [comp_assoc,h]
  rfl

end PlanarTiling.Splice
