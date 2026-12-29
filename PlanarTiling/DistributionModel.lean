import PlanarTiling.ScalePartition
import PlanarTiling.PairTaylor

/-! An invariant space of distributions. Every vector admits the
local finite-order estimates, including generators of controlled sequences. -/
noncomputable section
namespace PlanarTiling.Distribution
open Function Asymptotics Filter Topology Flat
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {U : Region} {v w : ℕ → Plane} {f : Scalar} {δ θ p q : SeqR}
    {I : Type} {S : Finset I} {x : I → ℕ → Plane} {C : I → ℕ → V} {u : ℕ → V}
variable {A : Type} [CommRing A] [Algebra ℂ A] {X Y : A}

structure Model (U : Region) (V : Type) [AddCommGroup V] [Module ℂ V] where
  val : V →ₗ[ℂ] Dual U
  inj : Injective val
  regular : ∀ a, Regular (val a)
  op : Plane → Module.End ℂ V
  intertwine : ∀ b a, val (op b a) = gen U b (val a)

variable (M : Model U V)

def Model.jet (m : ℕ) (b : Plane) : Module.End ℂ V :=
  ∑ k ∈ Finset.range (m+1), (k.factorial:ℂ)⁻¹ • (M.op b)^k

theorem Model.power (m : ℕ) (b : Plane) (a : V) :
    M.val ((M.op b ^ m) a) = (gen U b ^ m) (M.val a) := by
  induction m with
  | zero => simp
  | succ m h => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,
      M.intertwine,h]

theorem Model.jet_eq (m : ℕ) (b : Plane) (a : V) :
    M.val (M.jet m b a) = jetSum m b (M.val a) := by
  simp only [Model.jet,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    M.power,jetSum,one_div]

theorem Model.components (b : Plane) (a : V) :
    M.op b a = (b.1:ℂ) • M.op e₁ a + (b.2:ℂ) • M.op e₂ a := by
  apply M.inj
  rw [M.intertwine,map_add,map_smul,map_smul,M.intertwine,M.intertwine,gen_components]

theorem Model.op_bound (hv : Tendsto v L (𝓝 0)) (hu : Ctrl 1 u) :
    Ctrl 1 (fun n => M.op (v n) (u n)) := by
  obtain ⟨hx,hy⟩ := coord_tiny hv
  have h (a : SeqC) (ha : Tiny a) : a =O[L] (1 : SeqR) :=
    IsBigO.of_bound 1 (by simpa only [Pi.one_apply,norm_one,one_mul] using ha.bounded)
  have ht := ((hu.map (M.op e₁)).smul (h _ hx)).add ((hu.map (M.op e₂)).smul (h _ hy))
  rw [one_mul] at ht
  simp_rw [M.components (v _)]
  exact ht

theorem Model.power_bound (hv : Tendsto v L (𝓝 0)) (hu : Ctrl 1 u) (k : ℕ) :
    Ctrl 1 (fun n => (M.op (v n) ^ k) (u n)) := by
  induction k with
  | zero => simpa only [pow_zero,Module.End.one_apply] using hu
  | succ k ih =>
    simp only [pow_succ',Module.End.mul_apply]
    exact M.op_bound hv ih

theorem Model.jet_bound (hv : Tendsto v L (𝓝 0)) (hu : Ctrl 1 u) (m : ℕ) :
    Ctrl 1 (fun n => M.jet m (v n) (u n)) := by
  simp only [jet,LinearMap.sum_apply,LinearMap.smul_apply]
  exact sumCtrl (p := 1) (u := fun (k n : ℕ) => (k.factorial:ℂ)⁻¹ • (M.op (v n) ^ k) (u n))
    (Finset.range (m+1)) (fun k _ => (M.power_bound hv hu k).scale (k.factorial:ℂ)⁻¹)

end PlanarTiling.Distribution
