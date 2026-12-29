import PlanarTiling.Coverage

/-! Section 6. Full inverse images and the first row of (6.1). -/
namespace PlanarTiling.Construction
open Masks Reading

def F (t : Bool) (x : ℤ) : Prop :=
  if t then x%9 < 3 ∧ x%25 < 5 ∧ x%7 = 0
  else x%3 = 0 ∧ x%5 = 0 ∧ x%49 < 7

def P (t : Bool) (x : ℤ) : Prop := if t then x%2 = 0 else x%4 < 2
def A (t : Bool) (x : ℤ) := P t x ∧ F t x
def start (t : Bool) : ℤ := if t then 1 else 0

theorem F_congr {u v : ℤ} (t : Bool) (h : u ≡ v [ZMOD J]) : F t u ↔ F t v := by
  have e (d : ℤ) (hd : d ∣ J) : u%d = v%d := h.of_dvd hd
  unfold F
  rw [e 9 (by decide),e 25 (by decide),e 7 (by decide),
    e 3 (by decide),e 5 (by decide),e 49 (by decide)]

theorem P_congr {u v : ℤ} (t : Bool) (h : u ≡ v [ZMOD 4]) : P t u ↔ P t v := by
  have h2 : u%2 = v%2 := h.of_dvd (by decide)
  unfold P
  rw [h2,show u%4 = v%4 from h]

theorem A_congr {u v : ℤ} (t : Bool) (h : u ≡ v [ZMOD 4]) (g : u ≡ v [ZMOD J]) :
    A t u ↔ A t v := and_congr (P_congr t h) (F_congr t g)

theorem col_iff (t : Bool) (n : ℕ) :
    n ∈ cols t ↔ (start t ≤ (n:ℤ) ∧ (n:ℤ) < L + start t) ∧ A t n := by
  cases t <;> simp only [cols,Bool.false_eq_true,if_true,if_false,mem₀,mem₁,
    In₀,In₁,A,P,F,start,parameters.2.2.1,L] <;> omega

theorem column_unique {t : Bool} {n k : ℕ} (h : n ∈ cols t) (g : k ∈ cols t)
    (e : (n:ℤ) ≡ k [ZMOD L]) : n = k := by
  have r := ((col_iff _ _).mp h).1
  have s := ((col_iff _ _).mp g).1
  have a : ((n:ℤ)-start t)%L = ((k:ℤ)-start t)%L := e.sub_right _
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at a
  omega

theorem get_column {t : Bool} {x : ℤ} (hx : A t x) :
    ∃ n ∈ cols t, (n:ℤ) ≡ x [ZMOD L] := by
  let y := (x - start t)%L + start t
  have hy : start t ≤ y ∧ y < L + start t := by
    have hp : 0 < L := by decide
    have := Int.emod_lt_of_pos (x-start t) hp
    have := Int.emod_nonneg (x-start t) hp.ne'
    unfold y
    omega
  have hs : 0 ≤ start t := by cases t <;> decide
  have h : y ≡ x [ZMOD L] := by
    simpa only [sub_add_cancel] using (Int.mod_modEq (x-start t) L).add_right (start t)
  refine ⟨y.toNat,?_⟩
  rw [col_iff, Int.toNat_of_nonneg (hs.trans hy.1)]
  exact ⟨⟨hy,(A_congr t (h.of_dvd (by decide)) (h.of_dvd (by decide))).mpr hx⟩,h⟩

def digit (t : Bool) (p : ℤ) : ℤ := if p%2 = 0 then 0 else if t then 2 else 1

theorem digit_iff (t : Bool) (n : ℕ) (p : ℤ) :
    (P t n ∧ p ≡ (parityDigit n:ℤ) [ZMOD 2]) ↔ (n:ℤ) ≡ digit t p [ZMOD 4] := by
  cases t <;> simp only [P,parityDigit,digit,Int.ModEq,if_true,if_false,Bool.false_eq_true] <;>
    split_ifs <;> omega

def ChoiceAt (a : Matching) (t : Bool) (m p z : ℤ) (b : Bool) (n : ℕ) : Prop :=
  n ∈ cols t ∧ optionOK a t m p z b n

theorem first_iff (a : Matching) (t : Bool) (m p z : ℤ) (n : ℕ) :
    ChoiceAt a t m p z false n ↔
    n ∈ cols t ∧ (n:ℤ) ≡ digit t p [ZMOD 4] ∧ (n:ℤ) ≡ m [ZMOD K] := by
  simp only [ChoiceAt,optionOK,Bool.false_eq_true,if_false]
  refine and_congr_right fun hn => ?_
  have hp := ((col_iff _ _).mp hn).2.1
  have he : (m - (n:ℤ)) % K = 0 ↔ (n:ℤ) ≡ m [ZMOD K] := by
    rw [Int.modEq_iff_dvd,Int.dvd_iff_emod_eq_zero]
  rw [he,← digit_iff,and_iff_right hp,and_comm]

theorem first_only {a : Matching} {t : Bool} {m p z : ℤ} {n : ℕ}
    (ha : ChoiceAt a t m p z false n) : F t m := by
  obtain ⟨hn,_,he⟩ := (first_iff _ _ _ _ _ _).mp ha
  exact (F_congr t (he.of_dvd (by decide))).mp ((col_iff _ _).mp hn).2.2

theorem first_exists (a : Matching) (t : Bool) (m p z : ℤ) (hf : F t m) :
    ∃! n, ChoiceAt a t m p z false n := by
  obtain ⟨x,⟨_,_,hp,hk⟩,_⟩ := crt_lift (digit t p) m
  have hpd : P t (digit t p) := by
    cases t <;> simp only [P,digit,if_true,if_false,Bool.false_eq_true] <;> split <;> decide
  have ha : A t x := ⟨(P_congr t hp).mpr hpd,(F_congr t (hk.of_dvd (by decide))).mpr hf⟩
  obtain ⟨n,hn,he⟩ := get_column ha
  have hn' := (he.of_dvd (show (4:ℤ) ∣ L by decide)).trans hp
  have hn'' := (he.of_dvd (show K ∣ L by decide)).trans hk
  refine ⟨n,(first_iff _ _ _ _ _ _).mpr ⟨hn,hn',hn''⟩,?_⟩
  intro k h
  obtain ⟨hh,hu,hv⟩ := (first_iff _ _ _ _ _ _).mp h
  exact column_unique hh hn ((Int.modEq_and_modEq_iff_modEq_mul (m := 4) (n := K)
    (by decide)).mp ⟨hu.trans hn'.symm,hv.trans hn''.symm⟩)

end PlanarTiling.Construction
