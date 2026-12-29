import PlanarTiling.PhaseCircle
import PlanarTiling.PencilClosure
import Mathlib.Analysis.Asymptotics.Lemmas

/-! Sequences modulo errors of every order at a given scale. No
boundedness is imposed on the representatives of the quotient. -/
noncomputable section
namespace PlanarTiling.Flat
open Function Module Asymptotics Filter Topology
abbrev SeqC := ℕ → ℂ
abbrev SeqR := ℕ → ℝ
abbrev L : Filter ℕ := (tailU : Filter ℕ)
variable {δ : SeqR} {a b c : SeqC}

def errors (δ : SeqR) : Submodule ℂ SeqC where
  carrier := {x | ∀ m : ℕ, x =O[L] fun n => (δ n)^m}
  zero_mem' := fun _ => isBigO_zero _ _
  add_mem' hx hy := fun m => (hx m).add (hy m)
  smul_mem' z _ hx := fun m => (hx m).const_mul_left z

abbrev Q (δ : SeqR) := SeqC ⧸ errors δ
abbrev classOf (δ : SeqR) := (errors δ).mkQ

theorem zero_class : classOf δ a = 0 ↔ ∀ m : ℕ, a =O[L] fun n => (δ n)^m :=
  Submodule.Quotient.mk_eq_zero _

def Tiny (a : SeqC) := Tendsto a L (𝓝 0)

theorem Tiny.bounded (ha : Tiny a) : ∀ᶠ n in L, ‖a n‖ ≤ 1 :=
  (ha.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).mono fun _ h =>
    (show ‖_‖ < 1 by simpa only [dist_zero_right] using h).le

def actRaw (a : SeqC) : Module.End ℂ SeqC where
  toFun x := a * x
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

theorem preserve (δ : SeqR) (ha : Tiny a) :
    errors δ ≤ (errors δ).comap (actRaw a) := by
  intro x hx m
  obtain ⟨C,hC⟩ := (hx m).bound
  apply IsBigO.of_bound C
  filter_upwards [hC,ha.bounded] with n hn hn'
  change ‖a n * x n‖ ≤ _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hn').trans hn

def mult (δ : SeqR) (ha : Tiny a) : Module.End ℂ (Q δ) :=
  (errors δ).mapQ (errors δ) (actRaw a) (preserve δ ha)

theorem mult_class (δ : SeqR) (ha : Tiny a) (c : SeqC) :
    mult δ ha (classOf δ c) = classOf δ (a*c) := rfl

theorem mult_commute (δ : SeqR) (ha : Tiny a) (hb : Tiny b) :
    Commute (mult δ ha) (mult δ hb) := by
  apply LinearMap.ext
  intro u
  obtain ⟨v,rfl⟩ := (errors δ).mkQ_surjective u
  change classOf δ (a*(b*v)) = classOf δ (b*(a*v))
  rw [mul_left_comm]

theorem Tiny.linear (ha : Tiny a) (hb : Tiny b) (z : ℂ) : Tiny (a + z • b) := by
  simpa only [mul_zero,add_zero] using ha.add (hb.const_mul z)

theorem mult_linear (δ : SeqR) (ha : Tiny a) (hb : Tiny b) (z : ℂ) :
    mult δ (ha.linear hb z) = mult δ ha + z • mult δ hb := by
  apply LinearMap.ext
  intro u
  obtain ⟨v,rfl⟩ := (errors δ).mkQ_surjective u
  change mult δ (ha.linear hb z) (classOf δ v) =
    mult δ ha (classOf δ v) + z • mult δ hb (classOf δ v)
  rw [mult_class,mult_class,mult_class,add_mul,smul_mul_assoc,map_add,map_smul]

end PlanarTiling.Flat
