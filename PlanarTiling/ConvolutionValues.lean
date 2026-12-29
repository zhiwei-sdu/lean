import PlanarTiling.IrrationalConst

/-! A compactly supported indicator convolved with a locally
finite row has measurable level sets and countable range. The
coefficients are allowed to be arbitrary signed reals. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
open Project Shift
variable {A Ω : Region} {F H : Weight} {M : Config} {p : Plane} {S : Set ℝ}
variable {s : Finset Plane} {d : Plane → Plane} {g : ℝ → ℝ} {J : Finset ℝ}
variable {u : ℝ → ℝ → ℝ} {U : Set ℝ}
open LinearWindow

theorem local_formula (hw : LocFinite (support w)) (hb : Bornology.IsBounded U)
    {W : Set ℝ} (hW : Bornology.IsBounded W) :
    ∃ t : Finset ℝ, ∀ x ∈ W,
      LinearWindow.sum (light U) w x = ∑ z ∈ t, w z * light U (x-z) := by
  classical
  let F := hw _ (hW.sub hb)
  refine ⟨F.toFinset,fun x hx => finsum_eq_sum_of_support_subset _ ?_⟩
  intro z hz
  have hu : x-z ∈ U := by_contra fun h => right_ne_zero_of_mul hz (light_off h)
  exact F.mem_toFinset.mpr ⟨left_ne_zero_of_mul hz,_,hx,_,hu,sub_sub_cancel _ _⟩

theorem convolution_values (hw : LocFinite (support w)) (hm : MeasurableSet U)
    (hb : Bornology.IsBounded U) :
    (range (LinearWindow.sum (light U) w)).Countable ∧
      ∀ c, MeasurableSet {x | LinearWindow.sum (light U) w x = c} := by
  classical
  let W := fun n : ℕ => closedBall (0:ℝ) n
  choose t ht using fun n => local_formula hw hb (W := W n) isBounded_closedBall
  have hex (x : ℝ) : ∃ n, x ∈ W n := by
    obtain ⟨n,hn⟩ := exists_nat_gt (dist x 0)
    exact ⟨n,hn.le⟩
  constructor
  · let F := fun n => (fun s : Finset ℝ => ∑ z ∈ s, w z) ''
      (↑(t n).powerset : Set (Finset ℝ))
    have hf (n) : (F n).Countable := ((t n).powerset.finite_toSet.image _).countable
    apply (countable_iUnion hf).mono
    rintro _ ⟨x,rfl⟩
    obtain ⟨n,hn⟩ := hex x
    apply mem_iUnion.mpr
    refine ⟨n,(t n).filter (fun z => x-z ∈ U),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
    rw [ht n x hn]
    simp only [Finset.sum_filter,light,mul_ite,mul_one,mul_zero]
  intro c
  let G := fun n x => ∑ z ∈ t n, w z * light U (x-z)
  have hG (n) : Measurable (G n) := by
    apply Finset.measurable_fun_sum
    intro z _
    exact measurable_const.mul (Measurable.ite (hm.preimage (measurable_id.sub_const z))
      measurable_const measurable_const)
  have he : {x | LinearWindow.sum (light U) w x = c} =
      ⋃ n, W n ∩ {x | G n x = c} := by
    ext x
    constructor
    · intro h
      obtain ⟨n,hn⟩ := hex x
      exact mem_iUnion.mpr ⟨n,hn,(ht n x hn).symm.trans h⟩
    intro h
    obtain ⟨n,hn,hx⟩ := mem_iUnion.mp h
    exact (ht n x hn).trans hx
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    isClosed_closedBall.measurableSet.inter (measurableSet_eq_fun (hG n) measurable_const)

theorem constant_rate (hm : MeasurableSet U) (hb : Bornology.IsBounded U)
    (hw : Tame w) (he : Constant (light U) w c) :
    density w * volume.real U = c := by
  simpa only [Finset.sum_singleton] using section_rates {()} (fun _ => U) (fun _ => w)
    (fun _ _ => hm) (fun _ _ => hb) (fun _ _ => hw)
    (c := c) (by simpa only [Finset.sum_singleton] using he)

end PlanarTiling.LineMass
