import PlanarTiling.PhaseSample

/-! Periodicity of a polynomial phase can be tested on a single
arithmetic progression. In particular finite-order ambiguity in the
values does not obstruct an eventual choice of a global period. -/
noncomputable section
namespace PlanarTiling.Phase
open Function Set
variable {f g : Seq} {k p q : ℕ} {a : T}

def Cyclic (f : Seq) : Prop := ∃ q : ℕ, 0 < q ∧ Periodic f (q:ℤ)

theorem cyclic_of_const (he : f = fun _ => a) : Cyclic f := by
  rw [he]
  exact ⟨1,one_pos,fun _ => rfl⟩

theorem Cyclic.derivative (hf : Cyclic f) : Cyclic (deriv f) := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨p,hp,fun n => by simp only [deriv,add_right_comm n (p:ℤ),he _]⟩

theorem Cyclic.scaled (hf : Cyclic f) (p : ℕ) : Cyclic (Phase.scaled p f) := by
  obtain ⟨q,hq,he⟩ := hf
  exact ⟨q,hq,fun n => by simp only [Phase.scaled,he _]⟩

theorem Cyclic.sample (hf : Cyclic f) (p : ℕ) : Cyclic (Phase.sample p f) := by
  obtain ⟨q,hq,he⟩ := hf
  refine ⟨q,hq,fun n => ?_⟩
  have hh := he.nsmul p (↑p*n)
  simpa only [Phase.sample,mul_add,nsmul_eq_mul] using hh

theorem Cyclic.torsion (hf : Cyclic f) (he : deriv f = fun _ => a) :
    ∃ p : ℕ, 0 < p ∧ p • a = 0 := by
  obtain ⟨p,hp,hh⟩ := hf
  refine ⟨p,hp,?_⟩
  have h := congrFun (sample_top (k := 1) he p) 0
  simpa only [iterate_one,deriv,Phase.sample,zero_add,mul_one,mul_zero,hh.eq,
    sub_self,pow_one] using h.symm

theorem scaled_cyclic (hf : deriv^[k] f = 0) (hp : 0 < p) (he : Cyclic (scaled p f)) :
    Cyclic f := by
  induction k generalizing f with
  | zero => exact cyclic_of_const (a := 0) hf
  | succ k ih =>
    have hd := he.derivative
    rw [← deriv_scale p f] at hd
    obtain ⟨m,hm,h1⟩ := ih (f := deriv f) hf hd
    obtain ⟨n,hn,h2⟩ := he
    let q := n*m
    have hq : 0 < q := Nat.mul_pos hn hm
    have h3 : Periodic (deriv f) (q:ℤ) := by
      simpa only [q,Nat.cast_mul,zsmul_eq_mul,Int.cast_id] using h1.zsmul (n:ℤ)
    have h4 : Periodic (scaled p f) (q:ℤ) := by
      simpa only [q,Nat.cast_mul,zsmul_eq_mul,Int.cast_id,mul_comm (m:ℤ)] using h2.zsmul (m:ℤ)
    have h5 : deriv (shift q f) = deriv f := (shift_deriv q f).symm.trans (funext h3)
    obtain ⟨b,hb⟩ := same_deriv h5
    have ha (t : ℤ) : f (t+q) = f t + b := congrFun hb t
    have h0 : p • b = 0 := by
      have hx := h4 0
      simp only [scaled,ha,smul_add,add_eq_left] at hx
      exact hx
    have h6 (r : ℕ) (t : ℤ) : f (t+(r:ℤ)*q) = f t + r • b := by
      induction r with
      | zero => simp
      | succ r ih => rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,ha,ih,succ_nsmul,add_assoc]
    refine ⟨p*q,Nat.mul_pos hp hq,fun t => ?_⟩
    rw [Nat.cast_mul,h6,h0,add_zero]

theorem cyclic_of_sample (hf : deriv^[k] f = 0) (hq : 0 < q) (hs : Cyclic (sample q f)) :
    Cyclic f := by
  induction k generalizing f with
  | zero => exact cyclic_of_const (a := 0) hf
  | succ k ih =>
    obtain ⟨a,ha⟩ := top_const hf
    cases k with
    | zero => exact cyclic_of_const ha
    | succ k =>
      have hh := sample_top ha q
      rw [iterate_succ_apply'] at hh
      have he : Cyclic (deriv^[k] (sample q f)) := by
        clear hh ih hf ha
        induction k with
        | zero => exact hs
        | succ k hk =>
          rw [iterate_succ_apply']
          exact hk.derivative
      obtain ⟨p,hp,ht⟩ := he.torsion hh
      let m := p * q^(k+1)
      have hm : 0 < m := Nat.mul_pos hp (pow_pos hq _)
      have hkill : deriv^[k+1] (scaled m f) = 0 := by
        rw [← (deriv_scale m).iterate_right _ f,ha]
        funext x
        simp only [scaled,m,mul_smul,ht,Pi.zero_apply]
      apply scaled_cyclic hf hm
      exact ih hkill (hs.scaled m)

end PlanarTiling.Phase
