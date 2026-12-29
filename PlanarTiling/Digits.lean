import Mathlib.Data.Int.ModEq

namespace PlanarTiling.Slots

theorem high2 (x i : ℤ) (h : 0 ≤ i ∧ i < 2) :
    (x - 2*i)%4 < 2 ↔ x%4/2 = i := by
  have he : (x - 2*i)%4 = (x%4 - 2*i)%4 := ((Int.mod_modEq x 4).sub_right _).symm
  rw [he]
  have h' : 0 ≤ x%4 ∧ x%4 < 4 := by omega
  generalize x%4 = y at *
  omega

theorem high3 (x i : ℤ) (h : 0 ≤ i ∧ i < 3) :
    (x - 3*i)%9 < 3 ↔ x%9/3 = i := by
  have he : (x - 3*i)%9 = (x%9 - 3*i)%9 := ((Int.mod_modEq x 9).sub_right _).symm
  rw [he]
  have h' : 0 ≤ x%9 ∧ x%9 < 9 := by omega
  generalize x%9 = y at *
  omega

theorem high5 (x i : ℤ) (h : 0 ≤ i ∧ i < 5) :
    (x - 5*i)%25 < 5 ↔ x%25/5 = i := by
  have he : (x - 5*i)%25 = (x%25 - 5*i)%25 := ((Int.mod_modEq x 25).sub_right _).symm
  rw [he]
  have h' : 0 ≤ x%25 ∧ x%25 < 25 := by omega
  generalize x%25 = y at *
  omega

theorem high7 (x i : ℤ) (h : 0 ≤ i ∧ i < 7) :
    (x - 7*i)%49 < 7 ↔ x%49/7 = i := by
  have he : (x - 7*i)%49 = (x%49 - 7*i)%49 := ((Int.mod_modEq x 49).sub_right _).symm
  rw [he]
  have h' : 0 ≤ x%49 ∧ x%49 < 49 := by omega
  generalize x%49 = y at *
  omega

theorem lowDigit (x y : ℤ) {n : ℤ} : (x-y)%n = 0 ↔ x%n = y%n := by
  rw [← Int.dvd_iff_emod_eq_zero, ← Int.modEq_iff_dvd]
  exact eq_comm

theorem crt (p x y u : ℤ) : ∃ c : ℤ,
    c ≡ p [ZMOD 4] ∧ c ≡ x [ZMOD 9] ∧ c ≡ y [ZMOD 25] ∧ c ≡ u [ZMOD 49] := by
  refine ⟨11025*p + 34300*x + 15876*y + 27000*u,?_,?_,?_,?_⟩
  · simpa only [Int.zero_mul,Int.one_mul,Int.zero_add,Int.add_zero] using
      (((((show (11025:ℤ) ≡ 1 [ZMOD 4] by decide).mul_right p).add ((show (34300:ℤ) ≡ 0 [ZMOD 4] by decide).mul_right x)).add ((show (15876:ℤ) ≡ 0 [ZMOD 4] by decide).mul_right y)).add ((show (27000:ℤ) ≡ 0 [ZMOD 4] by decide).mul_right u))
  · simpa only [Int.zero_mul,Int.one_mul,Int.zero_add,Int.add_zero] using
      (((((show (11025:ℤ) ≡ 0 [ZMOD 9] by decide).mul_right p).add ((show (34300:ℤ) ≡ 1 [ZMOD 9] by decide).mul_right x)).add ((show (15876:ℤ) ≡ 0 [ZMOD 9] by decide).mul_right y)).add ((show (27000:ℤ) ≡ 0 [ZMOD 9] by decide).mul_right u))
  · simpa only [Int.zero_mul,Int.one_mul,Int.zero_add,Int.add_zero] using
      (((((show (11025:ℤ) ≡ 0 [ZMOD 25] by decide).mul_right p).add ((show (34300:ℤ) ≡ 0 [ZMOD 25] by decide).mul_right x)).add ((show (15876:ℤ) ≡ 1 [ZMOD 25] by decide).mul_right y)).add ((show (27000:ℤ) ≡ 0 [ZMOD 25] by decide).mul_right u))
  · simpa only [Int.zero_mul,Int.one_mul,Int.zero_add,Int.add_zero] using
      (((((show (11025:ℤ) ≡ 0 [ZMOD 49] by decide).mul_right p).add ((show (34300:ℤ) ≡ 0 [ZMOD 49] by decide).mul_right x)).add ((show (15876:ℤ) ≡ 0 [ZMOD 49] by decide).mul_right y)).add ((show (27000:ℤ) ≡ 1 [ZMOD 49] by decide).mul_right u))

end PlanarTiling.Slots
