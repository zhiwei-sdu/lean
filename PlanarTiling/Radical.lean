import PlanarTiling.Backward
import PlanarTiling.Relations

/-! An elementary radical property for annihilators of bounded
integer configurations. This works also on groups with torsion. -/
noncomputable section
namespace PlanarTiling.Shift
open Filter
variable {G I : Type*} [AddCommGroup G] {s : Finset I}
    {w : I → ℤ} {v : I → G} {f : G → ℤ} {B : ℕ}

theorem reduce_mask_square {p : ℕ}
    (h : act (mask ℤ s w v) (act (mask ℤ s w v) f) = 0) :
    act (mask (ZMod p) s w v)
      (act (mask (ZMod p) s w v) (fun y => (f y : ZMod p))) = 0 := by
  have e : act (mask (ZMod p) s w v) (fun y => (f y : ZMod p)) =
      fun x => ((act (mask ℤ s w v) f x : ℤ) : ZMod p) := funext (mask_mod s w v f p)
  funext x
  rw [e,mask_mod,h,Pi.zero_apply,Int.cast_zero,Pi.zero_apply]

theorem prime_square (hf : ∀ x, (f x).natAbs ≤ B)
    (h : act (mask ℤ s w v) (act (mask ℤ s w v) f) = 0)
    {p : ℕ} (hp : Nat.Prime p) (hb : mass s w * B < p) :
    act (mask ℤ s w (fun i => p • v i)) f = 0 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hmod := reduce_mask_square (p := p) h
  rw [show ∀ (a : RingOf (ZMod p) G) (b : G → ZMod p), act a (act a b) = act (a*a) b
      from fun a b => (funext (act_mul _ _ _)).symm] at hmod
  have hz := annihilator (mask (ZMod p) s w v ^ (p-2)) hmod
  rw [← pow_two,← pow_add,Nat.sub_add_cancel hp.two_le,prime_identity] at hz
  funext x
  apply small_lift ((mask_bound _ _ _ hf x).trans_lt hb)
  rw [← mask_mod,hz,Pi.zero_apply]

theorem mask_radical (hf : ∀ x, (f x).natAbs ≤ B)
    (h : act (mask ℤ s w v) (act (mask ℤ s w v) f) = 0) :
    act (mask ℤ s w v) f = 0 := by
  let m := (mass s w * B).factorial
  apply undilate _ _ _ _ m
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hm : 0 < m := Nat.factorial_pos _
  have hd : ∀ p : ℕ, Nat.Prime p → p ∣ 1+n*m → mass s w * B < p := by
    intro p hp hdiv
    by_contra! hle
    have e : p ∣ n*m := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hle) n
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left e).mpr hdiv)
  have hne : 1+n*m ≠ 1 := by have := Nat.mul_pos hn hm; omega
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd hne
  have he := prime_square hf h hp (hd _ hp hp')
  obtain ⟨k,hk⟩ := hp'
  have hk' : 0 < k := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hk; omega)
  have hh := composite_step hf he hk' (fun q hq hq' =>
    hd q hq (by rw [hk]; exact dvd_mul_of_dvd_right hq' p))
  rw [hk,mul_comm]
  simpa only [mul_smul] using hh

theorem act_radical {H : RingOf ℤ G} (hf : ∀ x, (f x).natAbs ≤ B)
    (h : act H (act H f) = 0) : act H f = 0 := by
  rw [← as_mask H] at h ⊢
  exact mask_radical hf h

end PlanarTiling.Shift
