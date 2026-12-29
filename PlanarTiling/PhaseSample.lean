import PlanarTiling.PhaseDensity

/-! Dilation multiplies a constant difference of order k by q^k.
All identities here are identities in the circle group. -/
noncomputable section
namespace PlanarTiling.Phase
open Function Set
variable {f : Seq} {k q : ℕ} {a : T}

def sample (q : ℕ) (f : Seq) : Seq := fun n => f (q*n)
def scaled (q : ℕ) (f : Seq) : Seq := fun n => q • f n

theorem sample_comp (q r : ℕ) (f : Seq) : sample r (sample q f) = sample (q*r) f := by
  funext n
  simp only [sample,Nat.cast_mul,mul_assoc]

theorem deriv_scale (q : ℕ) : Semiconj (scaled q) deriv deriv := by
  intro f
  funext n
  simp only [scaled,deriv,smul_sub]

theorem deriv_zero (hf : deriv f = 0) : f = fun _ => f 0 := by
  have hp : Periodic f 1 := fun n => sub_eq_zero.mp (congrFun hf n)
  funext n
  simpa only [zsmul_eq_mul,Int.cast_id,mul_one] using hp.zsmul_eq n

theorem top_const (hf : deriv^[k+1] f = 0) : ∃ a, deriv^[k] f = fun _ => a := by
  rw [iterate_succ_apply'] at hf
  exact ⟨_,deriv_zero hf⟩

theorem sample_deriv (q : ℕ) (f : Seq) :
    deriv (sample q f) = fun n => ∑ i ∈ Finset.range q, sample q (shift i (deriv f)) n := by
  funext n
  simp only [sample,shift,deriv,mul_add,mul_one]
  have h := Finset.sum_range_sub (fun i : ℕ => f (↑q*n+i)) q
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,add_assoc] using h.symm

theorem deriv_sum {ι : Type*} (s : Finset ι) (g : ι → Seq) (k : ℕ) :
    deriv^[k] (fun n => ∑ i ∈ s, g i n) = fun n => ∑ i ∈ s, deriv^[k] (g i) n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext n
    simp only [iterate_succ_apply',ih,deriv,Finset.sum_sub_distrib]

theorem sample_top (hf : deriv^[k] f = fun _ => a) (q : ℕ) :
    deriv^[k] (sample q f) = fun _ => (q^k) • a := by
  induction k generalizing f with
  | zero =>
    change f = fun _ => a at hf
    funext n
    simp only [iterate_zero_apply,sample,hf,pow_zero,one_smul]
  | succ k ih =>
    have hs (i : ℕ) : deriv^[k] (shift i (deriv f)) = fun _ => a := by
      rw [← (shift_deriv i).iterate_right k (deriv f),← iterate_succ_apply,hf]
      rfl
    rw [iterate_succ_apply,sample_deriv,
      deriv_sum _ (fun i : ℕ => sample q (shift i (deriv f))) k]
    funext n
    simp only [ih (hs _),Finset.sum_const,Finset.card_range,pow_succ',mul_smul]

theorem sample_kill (hf : deriv^[k] f = 0) (q : ℕ) :
    deriv^[k] (sample q f) = 0 := by
  have he := sample_top (a := 0) hf q
  simpa only [smul_zero] using he

end PlanarTiling.Phase
