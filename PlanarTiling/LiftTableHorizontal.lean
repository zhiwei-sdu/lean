import PlanarTiling.LiftTableVertical
import PlanarTiling.TableInterface

/-! A column is determined by the horizontal strip and the vertical level.
The first family only uses a parity choice. For the second family,
row independence of the digit permits the row itself to depend on that digit. -/
noncomputable section
namespace PlanarTiling.LiftTable
open Set CompactMasks

open Table

theorem allowed_congr (t : Bool) {a b : ℤ} (h : a ≡ b [ZMOD (k:ℤ)]) :
    Allowed t a ↔ Allowed t b := by
  have hm (r : ℤ) (hr : r ∣ (k:ℤ)) : a%r = b%r := h.of_dvd hr
  unfold Allowed
  rw [hm 9 (by decide), hm 25 (by decide), hm 7 (by decide), hm 3 (by decide),
    hm 5 (by decide), hm 49 (by decide)]

theorem allowed_base (t : Bool) (b : ℕ) :
    ValidBase t b ↔ b < 4*k ∧ 4 ∣ b ∧ Allowed t b := by
  cases t <;> simp only [ValidBase,Base₀,Base₁,Allowed,if_true,Bool.false_eq_true,if_false]
  all_goals omega

/-- The canonical representative of m modulo k that is divisible by 4. -/
theorem base_lift (m : ℤ) :
    ∃! b : ℕ, b < 4*k ∧ 4 ∣ b ∧ m ≡ (b:ℤ) [ZMOD (k:ℤ)] := by
  let a : ℤ := (33076*m)%44100
  have ha : 0 ≤ a ∧ a < 44100 := by unfold a; omega
  have he : (a.toNat:ℤ) = a := Int.toNat_of_nonneg ha.1
  have h₄ : 4 ∣ a.toNat := by unfold a; omega
  have hₖ : m ≡ (a.toNat:ℤ) [ZMOD (k:ℤ)] := by
    rw [he]
    have ht : (33076:ℤ) ≡ 1 [ZMOD (k:ℤ)] := by decide
    have he' := (Int.mod_modEq (33076*m) 44100).of_dvd (show (k:ℤ) ∣ 44100 by decide)
    simpa only [one_mul] using (he'.trans (ht.mul_right m)).symm
  refine ⟨a.toNat, ⟨by unfold k; omega,h₄,hₖ⟩,?_⟩
  rintro b ⟨hb,hb₄,hbₖ⟩
  have h : (b:ℤ) ≡ (a.toNat:ℤ) [ZMOD 44100] := by
    apply (Int.modEq_and_modEq_iff_modEq_mul (m := 4) (n := (k:ℤ)) (by decide)).mp
    exact ⟨by unfold Int.ModEq; omega,hbₖ.symm.trans hₖ⟩
  unfold k at hb
  have e : (b:ℤ)%44100 = (a.toNat:ℤ)%44100 := h
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at e
  omega

theorem index_mod {t : Bool} {n : ℕ} (hn : n ∈ indices t) :
    (n:ℤ) ≡ (baseIndex n:ℤ) [ZMOD (k:ℤ)] := by
  have e := (index_data hn).2.2
  unfold column at e
  split at e
  · rename_i he
    rw [he.1,← e]
    decide
  have h := congrArg (fun z : ℕ => (z:ℤ)) e
  push_cast at h
  rw [← h]
  unfold Int.ModEq
  rw [Int.add_mul_emod_self_right]

def First (t : Bool) (m : ℤ) (y : ℝ) (n : ℕ) : Prop :=
  n ∈ indices t ∧ m ≡ (n:ℤ) [ZMOD (k:ℤ)] ∧
    phase y (baseIndex n) ≡ parity n [ZMOD 2]

theorem first_only {t : Bool} {m : ℤ} {y : ℝ} {n : ℕ} (h : First t m y n) :
    Allowed t m := by
  have hc := h.2.1.trans (index_mod h.1)
  exact (allowed_congr t hc).mpr ((allowed_base t _).mp (index_data h.1).1).2.2

theorem digit_unique (t : Bool) (p : ℤ) :
    ∃! d, ValidDigit t d ∧ p ≡ (if d = 0 then 1 else 0) [ZMOD 2] := by
  by_cases h : p%2 = 1
  · refine ⟨0, ⟨Or.inl rfl, h⟩,?_⟩
    rintro d ⟨_,he⟩
    unfold Int.ModEq at he
    split at he <;> omega
  refine ⟨if t then 2 else 1,⟨Or.inr rfl,?_⟩,?_⟩
  · unfold Int.ModEq
    cases t <;> simp <;> omega
  rintro d ⟨hd,he⟩
  unfold Int.ModEq at he
  rcases hd with rfl | rfl
  · simp at he
    omega
  · rfl

theorem first_exists (t : Bool) (m : ℤ) (y : ℝ) (hm : Allowed t m) :
    ∃! n, First t m y n := by
  obtain ⟨b,⟨h₁,h₂,h₃⟩,hu⟩ := base_lift m
  have hb := (allowed_base t b).mpr ⟨h₁,h₂,(allowed_congr t h₃).mp hm⟩
  obtain ⟨d,⟨hd,hp⟩,hv⟩ := digit_unique t (phase y b)
  have hn := (index_iff t (column b d)).mpr ⟨b,hb,d,hd,rfl⟩
  obtain ⟨he,hf⟩ := recover_digit hb hd
  refine ⟨column b d,⟨hn,?_,?_⟩,?_⟩
  · have ha := index_mod hn
    rw [he] at ha
    exact h₃.trans ha.symm
  · rw [he,parity,hf]
    exact hp
  rintro n ⟨hn',hr,hs⟩
  obtain ⟨hb',hd',he'⟩ := index_data hn'
  obtain ⟨h₁',h₂'⟩ := base_bounds hb'
  have he₁ := hu _ ⟨h₁',h₂',hr.trans (index_mod hn')⟩
  rw [he₁] at hs
  have he₂ := hv (n%4) ⟨hd',hs⟩
  rw [he₁,he₂] at he'
  exact he'.symm

/-- The row containing the required interval, once its digit is fixed. -/
def row (t : Bool) (m : ℤ) (y : ℝ) (d : ℕ) :=
  phase y ((m:ℝ) - (d:ℝ)*k) - tag t m

variable {E : ℤ → ℤ → ℤ → Prop}

def Second (E : ℤ → ℤ → ℤ → Prop) (t : Bool) (m : ℤ) (y : ℝ) (n : ℕ) :=
  Select E t m (row t m y (n%4)) n

theorem second_exists (he : Good E) (t : Bool) (m : ℤ) (y : ℝ) (hm : ¬ Allowed t m) :
    ∃! n, Second E t m y n := by
  obtain ⟨a,ha,_⟩ := he.select_unique t m 0 hm
  obtain ⟨n,hn,hu⟩ := he.select_unique t m (row t m y (a%4)) hm
  refine ⟨n,?_,?_⟩
  · change Select E t m (row t m y (n%4)) n
    rw [he.select_same hn ha]
    exact hn
  intro b hb
  apply hu
  unfold Second at hb
  rwa [he.select_same hb ha] at hb

def Route (E : ℤ → ℤ → ℤ → Prop) (t : Bool) (m : ℤ) (y : ℝ) (e : Bool) (n : ℕ) :=
  if e then Second E t m y n else First t m y n

theorem route_index {t e : Bool} {m : ℤ} {y : ℝ} {n : ℕ}
    (h : Route E t m y e n) : n ∈ indices t := by
  cases e
  · exact (show First t m y n from h).1
  · exact (show Second E t m y n from h).1

theorem horizontal (he : Good E) (t : Bool) (m : ℤ) (y : ℝ) :
    ∃! p : Bool × ℕ, Route E t m y p.1 p.2 := by
  by_cases hm : Allowed t m
  · obtain ⟨n,hn,hu⟩ := first_exists t m y hm
    refine ⟨(false,n),hn,?_⟩
    rintro ⟨b,r⟩ h
    cases b
    · exact congrArg (Prod.mk false) (hu r h)
    · exact (he.select_off (show Second E t m y r from h) hm).elim
  obtain ⟨n,hn,hu⟩ := second_exists he t m y hm
  refine ⟨(true,n),hn,?_⟩
  rintro ⟨b,r⟩ h
  cases b
  · exact (hm (first_only (show First t m y r from h))).elim
  · exact congrArg (Prod.mk true) (hu r h)

end PlanarTiling.LiftTable
