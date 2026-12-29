import PlanarTiling.Operator
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.ZMod.Basic

/-! Prime dilation of an integer mask annihilating a bounded integer
configuration. The group and support of the configuration can be infinite. -/
noncomputable section
namespace PlanarTiling.Shift
open AddMonoidAlgebra
variable {I G : Type*} [AddCommGroup G]

def mask (R : Type*) [CommRing R] (s : Finset I) (w : I → ℤ) (v : I → G) :
    RingOf R G := ∑ i ∈ s, single (v i) (w i : R)

theorem mask_apply (s : Finset I) (w : I → ℤ) (v : I → G)
    {R : Type*} [CommRing R] (f : G → R) (x : G) :
    act (mask R s w v) f x = ∑ i ∈ s, (w i:R) * f (x+v i) := by
  simp only [mask,act_sum,act_single]

theorem prime_identity (s : Finset I) (w : I → ℤ) (v : I → G)
    {p : ℕ} [Fact (Nat.Prime p)] :
    mask (ZMod p) s w v ^ p = mask (ZMod p) s w (fun i => p • v i) := by
  letI : CharP (RingOf (ZMod p) G) p := char_ring _
  have h (z : ℤ) : (z : ZMod p)^p = (z : ZMod p) := (map_intCast (frobenius (ZMod p) p) z)
  unfold mask
  rw [← frobenius_def,map_sum]
  simp only [frobenius_def,single_pow,h]

theorem mask_mod (s : Finset I) (w : I → ℤ) (v : I → G)
    (f : G → ℤ) (p : ℕ) (x : G) :
    act (mask (ZMod p) s w v) (fun y => (f y:ZMod p)) x =
    ((act (mask ℤ s w v) f x : ℤ) : ZMod p) := by
  simp only [mask_apply,Int.cast_id,Int.cast_sum,Int.cast_mul]

def mass (s : Finset I) (w : I → ℤ) : ℕ := ∑ i ∈ s, (w i).natAbs

theorem mask_bound (s : Finset I) (w : I → ℤ) (v : I → G)
    {f : G → ℤ} {B : ℕ} (hf : ∀ x, (f x).natAbs ≤ B) (x : G) :
    (act (mask ℤ s w v) f x).natAbs ≤ mass s w * B := by
  rw [mask_apply,mass,Finset.sum_mul]
  have h : |∑ i ∈ s, (w i : ℤ)*f (x+v i)| ≤ ∑ i ∈ s, |(w i : ℤ)*f (x+v i)| :=
    Finset.abs_sum_le_sum_abs _ _
  have h' : (∑ i ∈ s, w i*f (x+v i)).natAbs ≤ ∑ i ∈ s, (w i*f (x+v i)).natAbs := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs,Nat.cast_sum]
    simpa only [Int.natCast_natAbs] using h
  simp only [Int.cast_id]
  apply h'.trans
  exact Finset.sum_le_sum fun i _ => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (hf _)

theorem small_lift {z : ℤ} {p : ℕ} (hz : z.natAbs < p) (hm : (z : ZMod p) = 0) : z = 0 := by
  have hd := (CharP.intCast_eq_zero_iff (ZMod p) p z).mp hm
  have ha := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at ha
  by_contra h
  exact hz.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr h) ha)

theorem prime_step {s : Finset I} {w : I → ℤ} {v : I → G}
    {f : G → ℤ} {B : ℕ} (hf : ∀ x, (f x).natAbs ≤ B)
    {p : ℕ} (hp : Nat.Prime p) (hb : mass s w * B < p)
    (h : act (mask ℤ s w v) f = 0) :
    act (mask ℤ s w (fun i => p • v i)) f = 0 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hmod : act (mask (ZMod p) s w v) (fun y => (f y:ZMod p)) = 0 := by
    funext x
    rw [mask_mod,h,Pi.zero_apply,Int.cast_zero,Pi.zero_apply]
  have hz := annihilator (mask (ZMod p) s w v ^ (p-1)) hmod
  rw [← pow_succ,Nat.sub_add_cancel hp.pos,prime_identity] at hz
  funext x
  apply small_lift ((mask_bound _ _ _ hf x).trans_lt hb)
  rw [← mask_mod,hz,Pi.zero_apply]

theorem composite_step {s : Finset I} {w : I → ℤ} {v : I → G}
    {f : G → ℤ} {B : ℕ} (hf : ∀ x, (f x).natAbs ≤ B)
    (h : act (mask ℤ s w v) f = 0) {n : ℕ} (hn : 0 < n)
    (hp : ∀ p : ℕ, Nat.Prime p → p ∣ n → mass s w * B < p) :
    act (mask ℤ s w (fun i => n • v i)) f = 0 := by
  induction n using Nat.recOnMul generalizing v with
  | zero => exact (lt_irrefl _ hn).elim
  | one => simpa only [one_smul] using h
  | prime n hprime => exact prime_step hf hprime (hp n hprime (dvd_refl n)) h
  | mul a b iha ihb =>
    have hb := ihb h (Nat.pos_of_mul_pos_left hn)
      (fun p hp' hd => hp p hp' (dvd_mul_of_dvd_right hd a))
    have ha := iha hb (Nat.pos_of_mul_pos_right hn)
      (fun p hp' hd => hp p hp' (dvd_mul_of_dvd_left hd b))
    simpa only [mul_smul] using ha

theorem progression {s : Finset I} {w : I → ℤ} {v : I → G}
    {f : G → ℤ} {B : ℕ} (hf : ∀ x, (f x).natAbs ≤ B)
    (h : act (mask ℤ s w v) f = 0) (k : ℕ) :
    act (mask ℤ s w (fun i => (1 + k * (mass s w * B).factorial) • v i)) f = 0 := by
  refine composite_step hf h (by omega) ?_
  intro p hp hd
  by_contra! hle
  exact hp.not_dvd_one ((Nat.dvd_add_iff_left
    (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hle) k)).mpr hd)

end PlanarTiling.Shift
