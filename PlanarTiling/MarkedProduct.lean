import PlanarTiling.MarkedComplexity
import PlanarTiling.LocalDifferences

/-! Each maximal label covers a vertical strip set. Applying
integer elimination to its first difference gives an annihilator.
The sum over the labels recovers the original, unweighted cover. -/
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

theorem tag_eq_part (ha : Admissible Ω) (hm : MeasurableSet Ω)
    (h : Coherent Ω (fun a : ↥A => f a.val)) (k : K) :
    tagSet A f k = part A (regionOf (fun a : ↥A => f a.val) k) := by
  ext x
  constructor
  · exact fun hx => ⟨hx.1,⟨x,hx.1⟩,hx.2,rfl⟩
  rintro ⟨hx,a,hk,he⟩
  exact ⟨hx,(h ⟨x,hx⟩ a (by rw [he]; exact touch_refl hm ha _)).trans hk⟩

theorem marked_product (ha : Admissible Ω) (hm : MeasurableSet Ω) (hc : Covers Ω A)
    (hl : LocFinite D) (hs : cols A - cols A ⊆ D)
    (hN : MaxMarks Ω D R n) (hw : Marked Ω A R w) (i : Fin n) :
    ProductZero (lamp (tagSet A w i)) := by
  obtain ⟨t,ht⟩ := column_period ha hm
  have he := (hw.1.block i).solves hm hc
  rw [← tag_eq_part ha hm hw.1 i] at he
  have hp : ((0,t) : Plane) ≠ 0 := fun h => ht.1.ne' (congrArg Prod.snd h)
  refine product_after_delta ha ?_ (lamp_binary _).limited he hp ?_
    (marked_flc ha hm hc hl hs hN hw ht i)
  · rw [lamp_support]
    exact (hc.locFinite ha).mono fun _ hx => hx.1
  apply zero_of_period _ (dvd_refl _)
  intro p
  simp only [strip,mem_setOf_eq,Prod.fst_add,add_zero]

theorem sum_tags [Fintype K] (A : Region) (f : Plane → K) :
    ∑ k, lamp (tagSet A f k) = lamp A := by
  classical
  funext x
  rw [Finset.sum_apply,Finset.sum_eq_single (f x)]
  · by_cases hx : x ∈ A
    · exact (lamp_on (show x ∈ tagSet A f (f x) from ⟨hx,rfl⟩)).trans (lamp_on hx).symm
    exact (lamp_off (show x ∉ tagSet A f (f x) from fun h => hx h.1)).trans (lamp_off hx).symm
  · exact fun _ _ hn => lamp_off (fun h => hn h.2.symm)
  simp

theorem product_with_flc_projection (ha : Admissible Ω) (hm : MeasurableSet Ω)
    (hc : Covers Ω A) (hl : FLC (cols A)) :
    ∃ B, Covers Ω B ∧ FLC (cols B) ∧ Recurrent B ∧ ProductZero (lamp B) := by
  let D := cols A - cols A
  obtain ⟨R,_,n,hN⟩ := max_marks ha hm hc (D := D) Subset.rfl
  obtain ⟨C,hC⟩ := hN.2.2.1
  have hF := marked_closed (D := D) ha hl R hN.2.1
  obtain ⟨B,hB,_⟩ := hF.minimal hC
  obtain ⟨hc',hs,w,hw⟩ := hB.1
  refine ⟨B,hc',LocFinite.mono hl hs,hB.recurrent hF,?_⟩
  rw [← sum_tags B w]
  exact product_sum _ _ (fun i _ => marked_product ha hm hc' hl hs hN hw i)

end PlanarTiling.Project
