import PlanarTiling.SmallTaylor

/-! Finite products of the first-order factors from Appendix A.
They commute, so a factor killing a signal may occur anywhere. -/
noncomputable section
namespace PlanarTiling.Distribution
open Set Function Metric Filter Topology
open scoped ContDiff Pointwise
variable {U K H : Region} {v w : Plane} {f g : Plane → ℂ}
variable {T : Dual U} {m : ℕ} {B C : ℝ}
variable {I : Type} [Fintype I] {F : I → Dual U} {h : ℕ → I → Plane}
variable {d : ℕ → ℝ} {a : I → Plane}

abbrev Factor := Plane × ℂ
def firstOrder (U : Region) (q : Factor) : Module.End ℂ (Dual U) :=
  derivative U q.1 - q.2 • LinearMap.id

def productD (U : Region) : List Factor → Module.End ℂ (Dual U)
  | [] => 1
  | q :: l => firstOrder U q * productD U l

def AdmissibleList (l : List Factor) := ∀ q ∈ l, q.1 ≠ 0

def Separated (F : I → Dual U) :=
  ∃ l, AdmissibleList l ∧ ∀ i, productD U l (F i) = 0

theorem firstOrder_comm (U : Region) (p q : Factor) :
    Commute (firstOrder U p) (firstOrder U q) := by
  apply LinearMap.ext
  intro S
  simp only [Module.End.mul_apply,firstOrder,LinearMap.sub_apply,
    LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,smul_sub]
  have ht : derivative U p.1 (derivative U q.1 S) =
      derivative U q.1 (derivative U p.1 S) :=
    LinearMap.congr_fun (derivative_comm U p.1 q.1).eq _
  rw [ht,smul_comm p.2 q.2]
  abel

theorem productD_comm (U : Region) (q : Factor) (l : List Factor) :
    Commute (firstOrder U q) (productD U l) := by
  induction l with
  | nil => rw [productD]; exact Commute.one_right _
  | cons p l ih => rw [productD]; exact (firstOrder_comm _ _ _).mul_right ih

theorem productD_append (U : Region) (l k : List Factor) :
    productD U (l ++ k) = productD U l * productD U k := by
  induction l with
  | nil => simp [productD]
  | cons p l ih => rw [List.cons_append,productD,productD,ih,mul_assoc]

theorem killed_factor {l : List Factor} {q : Factor} (hq : q ∈ l)
    (he : firstOrder U q T = 0) : productD U l T = 0 := by
  induction l with
  | nil => simp at hq
  | cons p l ih =>
    rw [productD]
    rcases List.mem_cons.mp hq with rfl|hp
    · rw [(productD_comm U q l).eq,Module.End.mul_apply,he,map_zero]
    rw [Module.End.mul_apply,ih hp,map_zero]

theorem gen_factor (U : Region) (v : Plane) :
    firstOrder U (v,0) = -gen U v := by
  simp [firstOrder,derivative,gen]

theorem moment_step (F : I → Dual U) (a : I → Plane) (w : Plane) (n : ℕ) :
    moment (fun j => gen U (a j - w) (F j)) a n =
      moment F a (n+1) - gen U w (moment F a n) := by
  rw [moment,moment,moment,map_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gen_sub,map_sub,pow_succ,Module.End.mul_apply]
  exact congrArg (_ - ·) (LinearMap.congr_fun ((gen_comm U (a j) w).pow_left n).eq _)

end PlanarTiling.Distribution
