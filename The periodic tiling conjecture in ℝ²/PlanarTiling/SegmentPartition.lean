import PlanarTiling.VerticalAtoms

/-! A countable partition proof of equality of sums of vertical length
measures on the quotient. No choice of a fundamental parallelogram is needed. -/
noncomputable section
namespace PlanarTiling.Splice
open Set MeasureTheory Function Corner
variable {u v : Plane} {ι κ : Type}

def Unambiguous (u v : Plane) (p : ι → Plane) (A : ι → Set ℝ) : Prop :=
  ∀ i j y z, y ∈ A i → z ∈ A j →
    proj u v (vertical (p i) y) = proj u v (vertical (p j) z) → i = j ∧ y = z

def Shadow (u v : Plane) (p : ι → Plane) (A : ι → Set ℝ) : Set (Tor u v) :=
  {g | ∃ i y, y ∈ A i ∧ proj u v (vertical (p i) y) = g}

variable {p : ι → Plane} {q : κ → Plane} {A : ι → Set ℝ} {B : κ → Set ℝ}

theorem partition_line [Countable κ] (ha : ∀ i, MeasurableSet (A i))
    (hb : ∀ j, MeasurableSet (B j)) (hu : Unambiguous u v q B)
    (he : Shadow u v p A ⊆ Shadow u v q B) (i : ι) :
    volume (A i) = ∑' j, ∑' d : ↥(spanL u v),
      volume (intersection (p i) (q j) d.val (A i) (B j)) := by
  letI := countable_span u v
  let W := fun b : κ × ↥(spanL u v) => intersection (p i) (q b.1) b.2.val (A i) (B b.1)
  have hw : A i = ⋃ b, W b := by
    ext y
    rw [mem_iUnion]
    constructor
    · intro hy
      obtain ⟨j,z,hz,hg⟩ := he ⟨i,y,hy,rfl⟩
      obtain ⟨d,hd⟩ := proj_by_span.mp hg.symm
      exact ⟨(j,d),intersection_iff.mpr ⟨hy,z,hz,hd⟩⟩
    rintro ⟨b,h⟩
    exact h.1
  have hd : Pairwise (onFun Disjoint W) := by
    rintro ⟨j,d⟩ ⟨k,e⟩ h
    apply disjoint_left.mpr
    intro y hy hz'
    obtain ⟨_,z,hz,hj⟩ := intersection_iff.mp hy
    obtain ⟨_,w,hw,hk⟩ := intersection_iff.mp hz'
    have hj' := (proj_by_span (u := u) (v := v)).mpr ⟨d,hj⟩
    have hk' := (proj_by_span (u := u) (v := v)).mpr ⟨e,hk⟩
    obtain ⟨rfl,rfl⟩ := hu j k z w hz hw (hj'.symm.trans hk')
    have heq : d = e := Subtype.ext (add_left_cancel (hj.trans hk.symm))
    exact h (Prod.ext rfl heq)
  calc
    _ = volume (⋃ b, W b) := congrArg volume hw
    _ = ∑' b, volume (W b) := measure_iUnion hd (fun b =>
      intersection_measurable _ _ _ (ha i) (hb b.1))
    _ = _ := ENNReal.tsum_prod (f := fun j (d : ↥(spanL u v)) =>
      volume (intersection (p i) (q j) d.val (A i) (B j)))

theorem match_lengths [Countable ι] [Countable κ] (ha : ∀ i, MeasurableSet (A i))
    (hb : ∀ j, MeasurableSet (B j)) (hu : Unambiguous u v p A) (hv : Unambiguous u v q B)
    (he : Shadow u v p A = Shadow u v q B) :
    (∑' i, volume (A i)) = ∑' j, volume (B j) := by
  simp_rw [partition_line ha hb hv he.le, partition_line hb ha hu he.ge]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun j => tsum_congr fun i => ?_
  let f := fun d : ↥(spanL u v) => volume (intersection (q j) (p i) d.val (B j) (A i))
  refine Eq.trans ?_ ((Equiv.neg ↥(spanL u v)).tsum_eq f)
  exact tsum_congr fun d => intersection_volume _ _ _ _ _

end PlanarTiling.Splice
