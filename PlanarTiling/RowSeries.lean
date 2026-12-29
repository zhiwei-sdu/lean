import PlanarTiling.RowOperator

/-! Locally finite sums of row operators. Moving a finite mask through
the sum only uses the finitely many rows seen at each evaluation point. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function Metric
open scoped Pointwise

def RowsCancel (P : ℝ → Pol) (f : Config) : Prop :=
  ∀ x, ∑ᶠ t, act (P t) f x = 0

structure Graded (h : Plane →+ ℝ) (P : ℝ → Pol) : Prop where
  row : ∀ t, Row h t (P t)
  locally : LocFinite (support P)

variable {h : Plane →+ ℝ} {P : ℝ → Pol} {f : Config} {A : ℝ}

theorem Graded.finite_at (hp : Graded h P) (hb : CrossBound h A f) (x : Plane) :
    (support (fun t => act (P t) f x)).Finite := by
  apply (hp.locally (Icc (h x-A) (h x+A)) isCompact_Icc.isBounded).subset
  intro t ht
  change act (P t) f x ≠ 0 at ht
  have he := abs_le.mp ((hp.row t).band hb ht)
  refine ⟨?_,by linarith [he.1,he.2],by linarith [he.1,he.2]⟩
  exact fun hz => ht (by rw [hz,act_zero])

theorem Graded.commute (hp : Graded h P) (hb : CrossBound h A f)
    (hz : RowsCancel P f) (q : Pol) : RowsCancel P (act q f) := by
  intro x
  simp only [act_swap (P _) q,as_sum q]
  have hf (a : Plane) (_ : a ∈ q.support) :
      (support fun t => q a * act (P t) f (x+a)).Finite :=
    (hp.finite_at hb (x+a)).subset fun _ hn => right_ne_zero_of_mul hn
  rw [finsum_sum_comm _ _ hf]
  exact Finset.sum_eq_zero fun i _ => by rw [← mul_finsum,hz _,mul_zero]

theorem Graded.actions (hp : Graded h P) (f : Config) :
    LocFinite {t | act (P t) f ≠ 0} := by
  apply hp.locally.mono
  intro t ht
  exact fun he => ht (by rw [he,act_null])

theorem Graded.reverse (hp : Graded h P) : Graded (-h) (fun t => P (-t)) := by
  constructor
  · intro t a ha
    change -(h a) = -t
    rw [hp.row _ _ ha,neg_neg]
  · intro W hw
    have hf := hp.locally (-W) hw.neg
    apply (hf.image (fun r => -r)).subset
    rintro t ⟨ht,hw'⟩
    exact ⟨-t,⟨ht,neg_mem_neg.mpr hw'⟩,neg_neg _⟩

theorem RowsCancel.reverse (hz : RowsCancel P f) : RowsCancel (fun t => P (-t)) f := by
  intro x
  refine Eq.trans ?_ (hz x)
  exact finsum_eq_of_bijective _ (Equiv.neg ℝ).bijective (fun _ => rfl)

theorem _root_.PlanarTiling.LocFinite.first_above {S : Set ℝ} (hs : LocFinite S) {a b : ℝ}
    (hb : b ∈ S) (he : a < b) : ∃ t ∈ S, a < t ∧ ∀ r ∈ S, a < r → t ≤ r := by
  classical
  have hf := hs (Ioc a b) (isCompact_Icc.isBounded.subset Ioc_subset_Icc_self)
  have hm : b ∈ hf.toFinset := hf.mem_toFinset.mpr ⟨hb,he,le_rfl⟩
  obtain ⟨t,ht,hmin⟩ := hf.toFinset.exists_min_image id ⟨b,hm⟩
  obtain ⟨ht',h1,h2⟩ := hf.mem_toFinset.mp ht
  refine ⟨t,ht',h1,fun r hr h => ?_⟩
  rcases le_total r b with hl|hl
  · exact hmin r (hf.mem_toFinset.mpr ⟨hr,h,hl⟩)
  · exact h2.trans hl

theorem _root_.PlanarTiling.LocFinite.right_gap {S : Set ℝ} (hs : LocFinite S) (a : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ S, a < r → a+δ ≤ r := by
  by_cases he : ∃ b ∈ S, a < b
  · obtain ⟨b,hb,hh⟩ := he
    obtain ⟨t,_,ht,hm⟩ := hs.first_above hb hh
    exact ⟨t-a,by linarith,fun r hr h => by rw [add_sub_cancel]; exact hm r hr h⟩
  exact ⟨1,one_pos,fun r hr h => (he ⟨r,hr,h⟩).elim⟩

end PlanarTiling.Shift
