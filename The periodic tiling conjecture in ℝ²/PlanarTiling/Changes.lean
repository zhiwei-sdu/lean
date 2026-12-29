import PlanarTiling.Mixed

/-! For a constant weighted sum of half-open intervals, the lower and
upper endpoints agree as signed point measures, up to the two endpoints
of the target. Test functions need not be measurable. -/

noncomputable section
namespace PlanarTiling.Intervals
open Set Mixed Filter
open scoped Topology
variable {ι : Type*} [Fintype ι] {a b : ι → ℝ} {w : ι → ℤ}
    {c d : ℝ} {k : ℤ} {A : Type*} [AddCommGroup A]

theorem ends (hab : ∀ i, a i ≤ b i) (hcd : c ≤ d)
    (h : ∀ x : ℝ, ∑ i, w i * bit (x ∈ Ico (a i) (b i)) = k * bit (x ∈ Ico c d))
    (z : ℝ) :
    ∑ i, w i * (bit (z = a i) - bit (z = b i)) = k * (bit (z = c) - bit (z = d)) := by
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i,
      bit (z ∈ Ico (a i) (b i)) - bit (z-t ∈ Ico (a i) (b i)) =
      bit (z = a i) - bit (z = b i) := by
    apply eventually_all.mpr
    intro i
    simpa only [sub_zero,sub_eq_zero] using interval (hab i) z 0
  obtain ⟨t,ht,ht'⟩ := (ev.and (interval hcd z 0)).exists
  simp only [sub_zero,sub_eq_zero] at ht'
  simp only [← ht,← ht',mul_sub,Finset.sum_sub_distrib,h]

theorem point_eval (s : Finset ℝ) (φ : ℝ → A) {x : ℝ} (hx : x ∈ s) :
    (∑ z ∈ s, bit (z=x) • φ z) = φ x := by
  rw [Finset.sum_eq_single_of_mem x hx,bit_yes rfl,one_smul]
  intro z _ hne
  rw [bit_no hne,zero_smul]

theorem eval_pair (s : Finset ℝ) (φ : ℝ → A) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (r : ℤ) :
    (∑ z ∈ s, (r * (bit (z=x) - bit (z=y))) • φ z) = r • (φ x - φ y) := by
  simp only [mul_smul,sub_smul,← Finset.smul_sum,Finset.sum_sub_distrib,
    point_eval s φ hx,point_eval s φ hy]

theorem test_ends (hab : ∀ i, a i ≤ b i) (hcd : c ≤ d)
    (h : ∀ x : ℝ, ∑ i, w i * bit (x ∈ Ico (a i) (b i)) = k * bit (x ∈ Ico c d))
    (φ : ℝ → A) :
    ∑ i, w i • (φ (a i) - φ (b i)) = k • (φ c - φ d) := by
  classical
  let s := insert c (insert d (Finset.univ.image a ∪ Finset.univ.image b))
  have ha (i : ι) : a i ∈ s := by
    simp only [s,Finset.mem_insert,Finset.mem_union]
    exact Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem a (Finset.mem_univ i))))
  have hb (i : ι) : b i ∈ s := by
    simp only [s,Finset.mem_insert,Finset.mem_union]
    exact Or.inr (Or.inr (Or.inr (Finset.mem_image_of_mem b (Finset.mem_univ i))))
  calc
    _ = ∑ i, ∑ z ∈ s, (w i * (bit (z=a i) - bit (z=b i))) • φ z :=
      Finset.sum_congr rfl fun i _ => (eval_pair s φ (ha i) (hb i) _).symm
    _ = ∑ z ∈ s, (k * (bit (z=c) - bit (z=d))) • φ z := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul,ends hab hcd h]
    _ = _ := eval_pair s φ (by simp [s]) (by simp [s]) k

end PlanarTiling.Intervals
