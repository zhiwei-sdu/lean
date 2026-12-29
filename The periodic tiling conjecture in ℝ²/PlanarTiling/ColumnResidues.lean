import PlanarTiling.BoundarySlice

/-! A column with positive period has one representative in a
fixed half-open interval for every orbit, with no multiplicity. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}
variable {Z : Set ℝ} {t : ℝ} {I : Type*} {d₀ : I → ℝ}

def liftZ (d₀ : I → ℝ) (t : ℝ) (j : I × ℤ) : ℝ := d₀ j.1 + j.2*t
def negIndex (I : Type*) (j : I × ℤ) : I × ℤ := (j.1,-j.2)

theorem neg_lift (d₀ : I → ℝ) (t : ℝ) (j : I × ℤ) :
    liftZ (-d₀) t j = -liftZ d₀ t (negIndex I j) := by
  simp only [liftZ,negIndex,Int.cast_neg,Pi.neg_apply]
  ring

theorem neg_injective (hi : Injective (liftZ d₀ t)) :
    Injective (liftZ (-d₀) t) := by
  intro a b he
  rw [neg_lift,neg_lift,neg_inj] at he
  have h := congrArg (negIndex I) (hi he)
  simpa [negIndex] using h

theorem Repeats.int (h : Repeats Z t) (x : ℝ) (n : ℤ) :
    x ∈ Z ↔ x+n*t ∈ Z := by
  have he : Periodic (fun x => x ∈ Z) t := fun y => propext (h y).symm
  exact Iff.of_eq (he.int_mul n x).symm

def baseZ (Z : Set ℝ) (t : ℝ) := Z ∩ Ico 0 t

theorem baseZ_finite (hl : LocFinite Z) (t : ℝ) : (baseZ Z t).Finite :=
  hl _ (isCompact_Icc.isBounded.subset Ico_subset_Icc_self)

theorem baseZ_injective (Z : Set ℝ) (ht : 0 < t) :
    Injective (liftZ (fun a : ↥(baseZ Z t) => a.val) t) := by
  rintro ⟨a,n⟩ ⟨b,m⟩ he
  change a.val + n*t = b.val + m*t at he
  have hn : a.val + n*t + (↑(-n) : ℝ)*t ∈ Ico 0 t := by
    rw [Int.cast_neg,neg_mul,add_neg_cancel_right]
    exact a.property.2
  have hm : a.val + n*t + (↑(-m) : ℝ)*t ∈ Ico 0 t := by
    rw [he,Int.cast_neg,neg_mul,add_neg_cancel_right]
    exact b.property.2
  have e := neg_inj.mp ((Strip.offset_unique ht _).unique hn hm)
  subst m
  exact Prod.ext (Subtype.ext (add_right_cancel he)) rfl

theorem Repeats.baseZ_range (h : Repeats Z t) (ht : 0 < t) :
    range (liftZ (fun a : ↥(baseZ Z t) => a.val) t) = Z := by
  ext x
  constructor
  · rintro ⟨⟨a,n⟩,rfl⟩
    exact (h.int _ n).mp a.property.1
  intro hx
  obtain ⟨n,hn,_⟩ := Strip.offset_unique ht x
  refine ⟨(⟨x+n*t,(h.int x n).mp hx,hn⟩,-n),?_⟩
  simp [liftZ]

end PlanarTiling.Project
