import PlanarTiling.SlopeElimination
import PlanarTiling.ControlTests

/-! Estimates of every order can be checked coordinate by coordinate.
The orders are unchanged by replacing the scale by a positive power. -/
noncomputable section
namespace PlanarTiling.Flat
open Function Module Asymptotics Filter Topology
variable {δ : SeqR} {a b c : SeqC}
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {x y : ℕ → V} {p q : SeqR}
variable {θ : SeqR} {A : Type} [CommRing A] [Algebra ℂ A] {X Y r : A}
    {s : ℕ → Plane} {u : ℕ → A}

theorem Scale.bdd (h : Scale δ) : δ =O[L] (1 : SeqR) := by
  apply IsBigO.of_bound 1
  filter_upwards [h.1.norm.eventually_lt_const (by simp : ‖(0:ℝ)‖ < 1)] with i hi
  simpa only [Pi.one_apply,norm_one,mul_one] using hi.le

theorem Scale.powers (h : Scale δ) {k : ℕ} (hk : 0 < k) : Scale (δ^k) := by
  constructor
  · simpa only [zero_pow hk.ne'] using h.1.pow k
  exact h.2.mono fun _ hn => pow_pos hn k

theorem Scale.weaken (h : Scale δ) {i j : ℕ} (hij : i ≤ j) : (δ^j) =O[L] (δ^i) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add]
  have h' : (δ^k) =O[L] ((1 : SeqR)^k) := h.bdd.pow _
  rw [one_pow] at h'
  have t : (δ^i * δ^k) =O[L] (δ^i * 1) := (isBigO_refl _ _).mul h'
  rwa [mul_one] at t

theorem Ctrl.bdd {k : ℕ} (hx : Ctrl (δ^k) x) (hd : Scale δ) : Ctrl 1 x :=
  hx.trans (by simpa using hd.weaken (Nat.zero_le k))

def FlatAt (δ : SeqR) (x : ℕ → V) := ∀ k : ℕ, Ctrl (δ^k) x

theorem FlatAt.scalar (hx : FlatAt δ x) (f : V →ₗ[ℂ] ℂ) :
    classOf δ (fun n => f (x n)) = 0 :=
  zero_class.mpr fun m => (hx m).scalar f

theorem flat_test (hx : Ctrl 1 x) (h : ∀ f : V →ₗ[ℂ] ℂ,
    classOf δ (fun n => f (x n)) = 0) : FlatAt δ x :=
  fun m => ctrl_from_bounded hx fun f => zero_class.mp (h f) m

theorem FlatAt.map (hx : FlatAt δ x) (f : V →ₗ[ℂ] W) :
    FlatAt δ (fun n => f (x n)) := fun k => (hx k).map f

theorem FlatAt.pow (hx : FlatAt δ x) (k : ℕ) : FlatAt (δ^k) x := by
  intro i
  rw [← pow_mul]
  exact hx _

theorem FlatAt.of_pow {k : ℕ} (hx : FlatAt (δ^k) x) (hd : Scale δ) (hk : 0 < k) :
    FlatAt δ x := by
  intro i
  have h := hx i
  rw [← pow_mul] at h
  exact h.trans (hd.weaken (Nat.le_mul_of_pos_left _ hk))

theorem ctrl_eliminate [IsDomain A] (hd : Scale δ) (hs : Tendsto s L (𝓝 0))
    (ho : ∃ k : ℕ, 0 < k ∧ (δ^k) =O[L] s)
    (ht : Detects X Y) (hr : r ≠ 0) (hu : Ctrl 1 u)
    (he : ∀ d : Derivation ℂ A A, FlatAt δ (fun n => shifted r X Y d (s n) (u n))) :
    FlatAt δ u := by
  obtain ⟨k,hk,h⟩ := ho
  obtain ⟨E,hE,hv⟩ := hu.range
  let v : ℕ → E := fun n => ⟨u n,hv n⟩
  apply FlatAt.of_pow _ hd hk
  exact flat_test hu (flat_form (u := v) (hd.powers hk) hs h ht hr fun d f =>
    ((he d).pow k).scalar f)

end PlanarTiling.Flat
