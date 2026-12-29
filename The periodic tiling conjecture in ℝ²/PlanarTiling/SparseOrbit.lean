import PlanarTiling.NormalizeSteps

/-! An arithmetic progression with an incommensurable step visits
each residue at most once. The sums over all finite initial parts
of such progressions take values in one finite set. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
variable {J L : Finset ℝ} {Y : Type*} {g : Y → ℝ → ℝ}

def ray (x a : ℝ) (n : ℕ) := x+n*a

def Sparse (w : ℝ → ℝ) (a : ℝ) : Prop :=
  (∀ x : ℝ, ∀ᶠ n : ℕ in atTop, w (ray x a n) = 0) ∧
    ∃ D : Set ℝ, D.Finite ∧ ∀ (x : ℝ) (N : ℕ), (∑ n ∈ Finset.range N, w (ray x a n)) ∈ D

theorem sparse_zero (a : ℝ) : Sparse 0 a :=
  ⟨fun _ => Eventually.of_forall fun _ => rfl, {0},finite_singleton _,by simp⟩

theorem Sparse.add (h : Sparse w a) (k : Sparse v a) : Sparse (w+v) a := by
  constructor
  · intro x
    filter_upwards [h.1 x,k.1 x] with n hn hn'
    rw [Pi.add_apply,hn,hn',add_zero]
  obtain ⟨D,hd,he⟩ := h.2
  obtain ⟨E,hE,hf⟩ := k.2
  exact ⟨D+E,hd.add hE,fun x n => by
    simp only [Pi.add_apply,Finset.sum_add_distrib]
    exact add_mem_add (he x n) (hf x n)⟩

theorem sparse_sum {g' : ℝ → ℝ → ℝ} (h : ∀ t ∈ J, Sparse (g' t) a) :
    Sparse (∑ t ∈ J, g' t) a := by
  induction J using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact sparse_zero _
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht]
    exact (h t (Finset.mem_insert_self _ _)).add (ih fun i hi => h _ (Finset.mem_insert_of_mem hi))

theorem orbit_injective (ha : a ≠ 0) (hn : ¬ Related a b) (x : ℝ) (m : ℕ → ℤ) :
    Injective (fun n => ray x a n + m n*b) := by
  intro i j he
  by_contra h
  have hi : (i:ℤ)-j ≠ 0 := by omega
  have he' : (((i:ℤ)-j : ℤ):ℝ)*a = ((m j - m i : ℤ):ℝ)*b := by
    rw [Int.cast_sub,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    simp only [ray] at he
    linarith
  have hj : m j - m i ≠ 0 := by
    intro h'
    rw [h',Int.cast_zero,zero_mul] at he'
    exact mul_ne_zero (Int.cast_ne_zero.mpr hi) ha he'
  exact hn ⟨_,_,hi,hj,he'⟩

theorem periodic_sparse (hl : LocFinite (support w)) (hp : Periodic w b)
    (hb : 0 < b) (ha : a ≠ 0) (hn : ¬ Related a b) : Sparse w a := by
  classical
  let F := Project.baseZ_finite hl b
  have h (x : ℝ) : ∃ m : ℕ → ℝ, Injective m ∧
      (∀ n, w (m n) = w (ray x a n)) ∧ ∀ n, m n ∈ Ico 0 b := by
    choose d hd _ using fun n => Strip.offset_unique hb (ray x a n)
    exact ⟨_,orbit_injective ha hn x d,fun n => hp.int_mul (d n) _,hd⟩
  constructor
  · intro x
    obtain ⟨m,hi,he,hm⟩ := h x
    obtain ⟨N,hN⟩ := (F.preimage hi.injOn).bddAbove
    filter_upwards [eventually_gt_atTop N] with n hn'
    rw [← he]
    exact by_contra fun hz => hn'.not_ge (hN (show n ∈ m ⁻¹' Project.baseZ (support w) b
      from ⟨hz,hm n⟩))
  refine ⟨(fun S : Finset ℝ => ∑ i ∈ S, w i) '' (↑F.toFinset.powerset : Set (Finset ℝ)),
    F.toFinset.powerset.finite_toSet.image _,?_⟩
  intro x N
  obtain ⟨m,hi,he,hm⟩ := h x
  let S := (Finset.range N).filter fun n => w (m n) ≠ 0
  refine ⟨S.image m,Finset.mem_powerset.mpr (Finset.image_subset_iff.mpr ?_),?_⟩
  · exact fun i hi => F.mem_toFinset.mpr ⟨(Finset.mem_filter.mp hi).2,hm i⟩
  change ∑ i ∈ S.image m, w i = _
  rw [Finset.sum_image hi.injOn]
  unfold S
  rw [Finset.sum_filter_of_ne (fun _ _ h => h)]
  exact Finset.sum_congr rfl fun i _ => he i

end PlanarTiling.LineMass
