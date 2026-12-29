import PlanarTiling.PhasePeriod

/-! Either a polynomial phase is periodic or its restriction to
every integral progression through zero is dense. -/
noncomputable section
namespace PlanarTiling.Phase
open Function Set
variable {f g : Seq} {k p q : ℕ} {a : T}

theorem cyclic_or_dense (hf : deriv^[k] f = 0) : Cyclic f ∨ DenseRange f := by
  induction k generalizing f with
  | zero => exact Or.inl (cyclic_of_const (a := 0) hf)
  | succ k ih =>
    obtain ⟨a,ha⟩ := top_const hf
    cases k with
    | zero => exact Or.inl (cyclic_of_const ha)
    | succ k =>
      by_cases h : addOrderOf a = 0
      · exact Or.inr (polynomial_dense h ha)
      have hp : 0 < addOrderOf a := Nat.pos_of_ne_zero h
      have hh := sample_top ha (addOrderOf a)
      have h0 : (addOrderOf a)^(k+1) • a = 0 :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_pow_self _ (Nat.succ_ne_zero k))
      rw [h0] at hh
      rcases ih hh with he|he
      · exact Or.inl (cyclic_of_sample hf hp he)
      · exact Or.inr (fun z => closure_mono (show range (sample (addOrderOf a) f) ⊆ range f by
          rintro _ ⟨n,rfl⟩; exact ⟨↑(addOrderOf a)*n,rfl⟩) (he z))

theorem dense_samples (hf : deriv^[k] f = 0) (hne : ¬Cyclic f) (hq : 0 < q) :
    DenseRange (sample q f) :=
  (cyclic_or_dense (sample_kill hf q)).resolve_left fun hc => hne (cyclic_of_sample hf hq hc)

theorem Cyclic.const_sample (hf : Cyclic f) :
    ∃ q : ℕ, 0 < q ∧ ∀ n, Phase.sample q f n = f 0 := by
  obtain ⟨q,hq,hp⟩ := hf
  refine ⟨q,hq,fun n => ?_⟩
  simpa only [Phase.sample,zsmul_eq_mul,Int.cast_id,mul_comm n] using hp.zsmul_eq n

theorem const_of_period (hp : Periodic f (p:ℤ)) (n : ℤ) :
    sample p f n = f 0 := by
  simpa only [Phase.sample,zsmul_eq_mul,Int.cast_id,mul_comm n] using hp.zsmul_eq n

theorem Cyclic.sub (hf : Cyclic f) (hg : Cyclic g) : Cyclic (f-g) := by
  obtain ⟨p,hp,hf⟩ := hf
  obtain ⟨q,hq,hg⟩ := hg
  have h1 : Periodic f (↑(p*q):ℤ) := by
    simpa only [Nat.cast_mul,nsmul_eq_mul,mul_comm (q:ℤ)] using hf.nsmul q
  have h2 : Periodic g (↑(p*q):ℤ) := by
    simpa only [Nat.cast_mul,nsmul_eq_mul] using hg.nsmul p
  exact ⟨_,Nat.mul_pos hp hq,fun n => by simp only [Pi.sub_apply,h1 n,h2 n]⟩

end PlanarTiling.Phase
