import PlanarTiling.Quotient

/-! Vertical segments modulo an arbitrary planar lattice. Partition them by
the integer-lattice displacement to the matching segment in a second family. -/
noncomputable section
namespace PlanarTiling.Splice
open PlanarTiling
open Set MeasureTheory Function Corner Filter Topology
open scoped Pointwise
variable {Λ : Region} {x y : ℝ} {p q u v : Plane}
variable {t s : Bool} {a b : Plane}

theorem countable_span (u v : Plane) : Countable ↥(spanL u v) := by
  apply Set.Countable.to_subtype
  apply (Set.countable_range (fun ij : ℤ × ℤ => ij.1 • u + ij.2 • v)).mono
  rintro _ ⟨m,n,rfl⟩
  exact ⟨(m,n),rfl⟩

def vertical (p : Plane) (y : ℝ) : Plane := p + (0,y)

def intersection (p q d : Plane) (A B : Set ℝ) :=
  {y ∈ A | p.1 + d.1 = q.1 ∧ y + (p.2+d.2-q.2) ∈ B}

theorem intersection_measurable (p q d : Plane) {A B : Set ℝ}
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    MeasurableSet (intersection p q d A B) := by
  by_cases h : p.1+d.1 = q.1
  · have he : intersection p q d A B = A ∩ (fun x => x + (p.2+d.2-q.2)) ⁻¹' B := by
      ext; simp [intersection,h]
    rw [he]
    exact ha.inter (hb.preimage (measurable_id.add_const _))
  have he : intersection p q d A B = ∅ := by ext; simp [intersection,h]
  rw [he]
  exact MeasurableSet.empty

theorem intersection_volume (p q d : Plane) (A B : Set ℝ) :
    volume (intersection p q d A B) = volume (intersection q p (-d) B A) := by
  rw [← measure_preimage_add_right volume (p.2+d.2-q.2) (intersection q p (-d) B A)]
  congr 1
  ext y
  simp only [intersection,mem_preimage,mem_setOf_eq,Prod.fst_neg,Prod.snd_neg,
    show y + (p.2+d.2-q.2) + (q.2 + -d.2 - p.2) = y by ring]
  exact ⟨fun h => ⟨h.2.2,by linarith [h.2.1],h.1⟩,fun h => ⟨h.2.2,by linarith [h.2.1],h.1⟩⟩

theorem intersection_iff {A B : Set ℝ} {d : Plane} :
    y ∈ intersection p q d A B ↔ y ∈ A ∧ ∃ z ∈ B, vertical p y + d = vertical q z := by
  simp only [intersection,vertical,mem_setOf_eq,Prod.ext_iff,Prod.fst_add,Prod.snd_add,add_zero]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h,k⟩
    exact ⟨_,k,h,by linarith⟩
  rintro ⟨z,hz,h,k⟩
  exact ⟨h,by rwa [show y+(p.2+d.2-q.2) = z by linarith]⟩

theorem proj_by_span {p q : Plane} :
    proj u v p = proj u v q ↔ ∃ d : ↥(spanL u v), p + d.val = q := by
  constructor
  · intro h
    exact ⟨⟨-p+q,QuotientAddGroup.eq.mp h⟩,add_neg_cancel_left p q⟩
  rintro ⟨d,rfl⟩
  apply QuotientAddGroup.eq.mpr
  rw [neg_add_cancel_left]
  exact d.property

end PlanarTiling.Splice
