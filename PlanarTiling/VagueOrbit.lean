import PlanarTiling.VagueDisplacement

/-! The orbit closure in the product of all test coordinates.
Translations of a locally finite measure act continuously along
converging lists of exact local patches. -/
noncomputable section
namespace PlanarTiling.Vague
open Set Function Metric Filter Topology MeasureTheory Shift Sites
open scoped Pointwise
variable {A B Ω : Region} {p q : Plane} {r : ℝ}
variable {f g : Config} {X : Type*} {l : Filter X} {C : X → Region}
  {m : X → ↥A → Plane} {u : Ultrafilter X}
variable {T : X → Config} {v : X → Plane}

def hull (f : Config) : Set Data := closure (range (fun p => read (move f p)))

theorem read_move (f : Config) (p : Plane) (φ : Test) :
    read (move f p) φ = ∑ᶠ z, (f z:ℝ) * φ.val (z-p) := by
  apply finsum_eq_of_bijective _ (Equiv.addRight p).bijective
  intro x
  simp only [move,Equiv.coe_addRight,add_sub_cancel_right]

theorem read_eq (φ : Test) (he : ∀ z ∈ support φ.val, f z = g z) :
    read f φ = read g φ := by
  apply finsum_congr
  intro z
  by_cases hz : z ∈ support φ.val
  · rw [he z hz]
  rw [notMem_support.mp hz,mul_zero,mul_zero]

theorem moved_limit (hf : LocFinite (support f)) (h : AgreeLimit l f T)
    (hp : Tendsto v l (𝓝 p)) :
    Tendsto (fun i => read (move (T i) (v i))) l (𝓝 (read (move f p))) := by
  classical
  apply tendsto_pi_nhds.mpr
  intro φ
  let W := support φ.val + ball p 1
  have hb : Bornology.IsBounded W := (Test.bounded φ).add isBounded_ball
  let S := (hf W hb).toFinset
  have he {q : Plane} (hq : q ∈ ball p 1) :
      read (move f q) φ = ∑ z ∈ S, (f z:ℝ) * φ.val (z-q) := by
    rw [read_move]
    refine finsum_eq_sum_of_support_subset _ ?_
    intro z hz
    have hn : f z ≠ 0 := fun he => left_ne_zero_of_mul hz (by rw [he,Int.cast_zero])
    exact (hf W hb).mem_toFinset.mpr ⟨hn,z-q,right_ne_zero_of_mul hz,q,hq,sub_add_cancel _ _⟩
  rw [he (mem_ball_self one_pos)]
  have ht : Tendsto (fun i => ∑ z ∈ S, (f z:ℝ) * φ.val (z-v i)) l
      (𝓝 (∑ z ∈ S, (f z:ℝ) * φ.val (z-p))) := by
    refine tendsto_finset_sum _ fun z _ => tendsto_const_nhds.mul ?_
    exact (φ.property.1.tendsto _).comp (tendsto_const_nhds.sub hp)
  apply ht.congr'
  filter_upwards [h W hb,hp.eventually (ball_mem_nhds p one_pos)] with i h₁ h₂
  rw [← he h₂]
  exact read_eq φ fun z hz => h₁ _ (add_mem_add hz h₂)

theorem orbit_continuous (hf : LocFinite (support f)) :
    Continuous (fun p => read (move f p)) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  exact moved_limit (T := fun _ => f) hf
    (fun _ _ => Eventually.of_forall fun _ _ _ => rfl) (v := id) (tendsto_id (α := Plane))

theorem move_copy (f : Config) (p : Plane) : LocalCopy (move f p) f :=
  fun _ _ => ⟨p,fun _ _ => rfl⟩

theorem copy_into (h : LocalCopy g f) : read g ∈ hull f := by
  choose v hv using fun n : ℕ => h (ball 0 n) isBounded_ball
  have ht : Tendsto (fun n => read (move f (v n))) atTop (𝓝 (read g)) := by
    apply tendsto_pi_nhds.mpr
    intro φ
    obtain ⟨r,hr⟩ := (isBounded_iff_subset_ball (0:Plane)).mp (Test.bounded φ)
    obtain ⟨N,hN⟩ := exists_nat_gt r
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    exact read_eq φ fun z hz => hv n z (ball_subset_ball
      (hN.le.trans (Nat.cast_le.mpr hn)) (hr hz))
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => ⟨v n,rfl⟩)

end PlanarTiling.Vague
