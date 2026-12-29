import PlanarTiling.ComparableSeparation
import PlanarTiling.RescaleCoefficients

/-! A cluster consists of displacements some positive power of whose
length is bounded by the reference scale. -/
noncomputable section
namespace PlanarTiling.Flat
open Function Module Asymptotics Filter Topology
variable {δ θ : SeqR} {I : Type} {S : Finset I} {x : I → ℕ → Plane}
    {i j k : I} {v w : ℕ → Plane}

def mag (v : ℕ → Plane) : SeqR := fun n => ‖v n‖

def Close (δ : SeqR) (v : ℕ → Plane) : Prop :=
  ∃ k : ℕ, 0 < k ∧ (mag v ^ k) =O[L] δ

theorem close_zero (δ : SeqR) : Close δ 0 := by
  refine ⟨1,one_pos,?_⟩
  rw [pow_one]
  exact (isBigO_zero δ L (E' := Plane)).norm_left

theorem Close.of_le (hw : Close δ w) (h : v =O[L] w) : Close δ v := by
  obtain ⟨k,hk,ho⟩ := hw
  exact ⟨k,hk,(h.norm_left.norm_right.pow k).trans ho⟩

theorem Close.swap (hw : Close δ (v - w)) : Close δ (w - v) := by
  apply hw.of_le
  have h : (-(v-w)) =O[L] (v-w) := (isBigO_refl _ _).neg_left
  rwa [neg_sub] at h

theorem Close.add (hv : Close δ v) (hw : Close δ w) : Close δ (v + w) := by
  rcases total_order v w with he|he
  · exact hw.of_le (he.add (isBigO_refl _ _))
  exact hv.of_le ((isBigO_refl _ _).add he)

theorem Close.chain {u : ℕ → Plane} (hv : Close δ (v - w)) (hw : Close δ (w - u)) :
    Close δ (v - u) := by simpa only [sub_add_sub_cancel] using hv.add hw

theorem remote (hd : Scale δ) (h : ¬Close δ v) (k : ℕ) : δ =O[L] (mag v ^ k) := by
  by_cases hk : k = 0
  · rw [hk,pow_zero]; exact hd.bdd
  exact (total_order δ (mag v ^ k)).resolve_right (fun e => h ⟨k,Nat.pos_of_ne_zero hk,e⟩)

def Many (S : Finset I) := ∃ i ∈ S, ∃ j ∈ S, i ≠ j

structure Positions (S : Finset I) (x : I → ℕ → Plane) : Prop where
  small : ∀ i ∈ S, Tendsto (x i) L (𝓝 0)
  distinct : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ᶠ n in L, x i n ≠ x j n

structure Spacing (δ : SeqR) (S : Finset I) (x : I → ℕ → Plane) : Prop where
  scale : Scale δ
  lower : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ =O[L] (x i - x j)
  tight : Many S → ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ Close δ (x i - x j)

theorem Positions.restrict {T : Finset I} (h : Positions S x) (ht : T ⊆ S) :
    Positions T x :=
  ⟨fun i hi => h.small i (ht hi),fun i hi j hj => h.distinct i (ht hi) j (ht hj)⟩

theorem Positions.diff (h : Positions S x) (hi : i ∈ S) (hj : j ∈ S) :
    Tendsto (x i - x j) L (𝓝 0) := by
  simpa only [sub_zero] using (h.small _ hi).sub (h.small _ hj)

theorem Positions.length (h : Positions S x) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    Scale (mag (x i - x j)) := by
  refine ⟨by simpa only [norm_zero] using (h.diff hi hj).norm,?_⟩
  exact (h.distinct _ hi _ hj hne).mono fun _ he => norm_pos_iff.mpr (sub_ne_zero.mpr he)

end PlanarTiling.Flat
