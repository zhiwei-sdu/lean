import PlanarTiling.FoldHeight

/-! Compare the two orders of a double sum of nonnegative lengths.
One nonzero vertical section suffices and no choice of a pointwise
representative of an almost everywhere identity is needed. -/
noncomputable section
namespace PlanarTiling.Strip.Layer
open Set Filter MeasureTheory
variable {N : ℝ} (L M : Layer N) {f : ℝ → ENNReal}

def cross (f : ℝ → ENNReal) (x : ℝ) : ENNReal :=
  ∑ b : ↥M.D, ∑ a : ↥L.D, fold f N (x-b.val.1-a.val.1)

theorem cross_swap (f : ℝ → ENNReal) (x : ℝ) : L.cross M f x = M.cross L f x := by
  unfold cross
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [sub_right_comm]

theorem cross_grid (h : ∀ᵐ x ∂volume, L.Balance f x) :
    ∀ᵐ x ∂volume, ∃ m : ℕ, L.cross M f x = m • ENNReal.ofReal L.t := by
  classical
  have hb : ∀ᵐ x ∂volume, ∀ b : ↥M.D, L.Balance f (x-b.val.1) :=
    ae_all_iff.mpr (fun b => (measurePreserving_sub_right volume b.val.1).quasiMeasurePreserving.ae h)
  filter_upwards [hb] with x hx
  refine ⟨(Finset.univ.filter (fun b : ↥M.D => x-b.val.1 ∈ L.U)).card,?_⟩
  rw [← Finset.sum_const,Finset.sum_filter]
  exact Finset.sum_congr rfl (fun b _ => hx b)

theorem cross_pos (a : ↥L.D) (b : ↥M.D) (hf : ¬ ∀ᵐ z ∂volume, f z = 0) :
    ¬ ∀ᵐ x ∂volume, L.cross M f x = 0 := by
  classical
  intro h
  apply hf
  filter_upwards [(measurePreserving_add_right volume (a.val.1+b.val.1)).quasiMeasurePreserving.ae h]
    with z hz
  let x := z + (a.val.1+b.val.1)
  change L.cross M f x = 0 at hz
  have hs : f z ≤ fold f N (x-b.val.1-a.val.1) := by
    have ht := ENNReal.le_tsum (f := fun n : ℤ => f (x-b.val.1-a.val.1-n*N)) 0
    simpa only [fold,Int.cast_zero,zero_mul,sub_zero,x,← add_assoc,add_sub_cancel_right] using ht
  apply le_antisymm _ (zero_le _)
  rw [← hz]
  unfold cross
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ b))
  exact hs.trans (Finset.single_le_sum (f := fun u : ↥L.D => fold f N (x-b.val.1-u.val.1))
    (fun _ _ => zero_le _) (Finset.mem_univ a))

theorem common_value (a : ↥L.D) (b : ↥M.D) (hf : ¬ ∀ᵐ z ∂volume, f z = 0)
    (h : ∀ᵐ x ∂volume, L.Balance f x) (k : ∀ᵐ x ∂volume, M.Balance f x) :
    ∃ m n : ℕ, 0 < (m:ℝ) / M.t ∧ (m:ℝ) / M.t = (n:ℝ) / L.t := by
  by_contra hn
  apply L.cross_pos M a b hf
  filter_upwards [L.cross_grid M h,M.cross_grid L k] with x hx hy
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn'⟩ := hy
  by_cases hz : m = 0
  · rw [hm,hz,zero_smul]
  have eq := congrArg ENNReal.toReal (hm.symm.trans ((L.cross_swap M f x).trans hn'))
  rw [ENNReal.toReal_nsmul,ENNReal.toReal_nsmul,ENNReal.toReal_ofReal L.tpos.le,
      ENNReal.toReal_ofReal M.tpos.le,nsmul_eq_mul,nsmul_eq_mul] at eq
  exact (hn ⟨m,n,div_pos (by positivity) M.tpos,
    (div_eq_div_iff M.tpos.ne' L.tpos.ne').mpr eq⟩).elim

theorem cross_values {Ω : Region} (ha : Admissible Ω) (hl : L.Valid Ω)
    (hm : M.Valid Ω) (a : ↥L.D) (b : ↥M.D) :
    ∃ m n : ℕ, 0 < (m:ℝ) / M.t ∧ (m:ℝ) / M.t = (n:ℝ) / L.t := by
  obtain ⟨V,_,hv,he⟩ := ha.2.1.exists_measurable_superset_ae_eq
  have hp : 0 < volume V := by rw [measure_congr he]; exact ha.2.2
  exact L.common_value M a b (height_nonzero hv hp)
    (L.balance ha hl hv he) (M.balance ha hm hv he)

end PlanarTiling.Strip.Layer
