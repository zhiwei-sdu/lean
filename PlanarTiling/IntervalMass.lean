import PlanarTiling.MassBound

/-! Signed mass of a half-open interval. The signed convention
makes the cocycle identity valid in every order of the endpoints. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}

def before (b z : ℝ) : ℝ := if z < b then 1 else 0

def spanWeight (a b z : ℝ) := before b z - before a z

def charge (w : ℝ → ℝ) (a b : ℝ) : ℝ := ∑ᶠ z, w z * spanWeight a b z

theorem span_norm (a b z : ℝ) : |spanWeight a b z| ≤ 1 := by
  unfold spanWeight before
  split_ifs <;> norm_num

theorem span_dist (h : spanWeight a b z ≠ 0) : dist z a ≤ |b-a| := by
  rw [Real.dist_eq]
  unfold spanWeight before at h
  split_ifs at h <;> simp only [sub_self,ne_eq,not_true_eq_false] at h
  all_goals
    rw [abs_le]
    constructor <;> linarith [le_abs_self (b-a),neg_le_abs (b-a),abs_nonneg (b-a)]

theorem span_eq (h : a ≤ b) (z : ℝ) :
    spanWeight a b z = if z ∈ Ico a b then 1 else 0 := by
  unfold spanWeight before
  simp only [mem_Ico]
  split_ifs <;> first | norm_num; done | grind

theorem finite_charge (h : LocFinite (support w)) (a b : ℝ) :
    (support (fun z => w z * spanWeight a b z)).Finite := by
  apply (h (closedBall a (|b-a|)) isBounded_closedBall).subset
  exact fun _ hx => ⟨left_ne_zero_of_mul hx,span_dist (right_ne_zero_of_mul hx)⟩

theorem charge_le (h : Bound w R C) (hl : LocFinite (support w)) (he : |b-a| ≤ R) :
    |charge w a b| ≤ C := by
  simpa only [mul_one] using bounded_finsum h (x := a) hl zero_le_one
    (fun _ hx => (span_dist hx).trans he) (span_norm a b)

theorem charge_add (h : LocFinite (support w)) (a b c : ℝ) :
    charge w a b + charge w b c = charge w a c := by
  rw [charge,charge,charge,← finsum_add_distrib (finite_charge h a b) (finite_charge h b c)]
  exact finsum_congr fun z => by simp only [spanWeight]; ring

theorem charge_self (w : ℝ → ℝ) (a : ℝ) : charge w a a = 0 := by
  simp [charge,spanWeight]

theorem charge_sub (hw : LocFinite (support w)) (hv : LocFinite (support v)) (a b : ℝ) :
    charge (w-v) a b = charge w a b - charge v a b := by
  simp only [charge,Pi.sub_apply,sub_mul]
  exact finsum_sub_distrib (finite_charge hw a b) (finite_charge hv a b)

theorem charge_shift (w : ℝ → ℝ) (t a b : ℝ) :
    charge (fun z => w (z+t)) a b = charge w (a+t) (b+t) := by
  apply finsum_eq_of_bijective _ (Equiv.addRight t).bijective
  intro z
  simp [spanWeight,before]

end PlanarTiling.LineMass
