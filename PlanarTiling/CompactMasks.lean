import PlanarTiling.Masks

/-!
The masks from the 420-rectangle construction, with the column of
index 2k moved to 6k.  Their residue counts give the integer part of
Proposition 3.1 once the two one-dimensional covering equations hold.
-/

namespace PlanarTiling.CompactMasks
open IntegerLevel
open Masks (blocks blocks_length blocks_mem blocks_nodup blocks_mod)

def k : ℕ := 11025
def N : ℕ := 6 * k
def D : ℕ := 2 * k

theorem parameters : k = 3^2 * 5^2 * 7^2 ∧ N = 66150 ∧ D = 22050 := by decide

/-- The two rows of the column table, before choosing a column of the pair. -/
def Base₀ (b : ℕ) : Prop := b < 4*k ∧ 4 ∣ b ∧ 3 ∣ b ∧ 5 ∣ b ∧ b%49 < 7
def Base₁ (b : ℕ) : Prop := b < 4*k ∧ 4 ∣ b ∧ b%9 < 3 ∧ b%25 < 5 ∧ 7 ∣ b

def column (b d : ℕ) := if b = 0 ∧ d = 2 then N else b + d*k

/-- For the first mask, j is the residue modulo 14 of the final column.
For the second, i records the block and the residue modulo 25, while
j records the choice of column and the residue modulo 9. -/
def base₀ (i j : ℕ) := 2940*i + (540*(j%7))%2940
def base₁ (i j : ℕ) := 6300*(i/5) + (2800*(j%3) + 3276*(i%5))%6300
def enc₀ (i j : ℕ) := column (base₀ i j) (j%2)
def enc₁ (i j : ℕ) := column (base₁ i j) (2*(j/3))

def S₀ := blocks 14 enc₀ 15
def S₁ := blocks 6 enc₁ 35

theorem counts : S₀.length = 210 ∧ S₁.length = 210 := by
  unfold S₀ S₁
  rw [blocks_length, blocks_length]
  decide

theorem digits₀ (i j : ℕ) :
    base₀ i j / 2940 = i ∧ base₀ i j % 60 = 0 ∧ base₀ i j % 49 = j%7 := by
  unfold base₀
  refine ⟨by omega, ?_, ?_⟩ <;>
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide), Nat.mul_mod 2940, Nat.mul_mod 540] <;>
    simp only [Nat.reduceMod, Nat.zero_mul, Nat.one_mul, Nat.zero_mod, Nat.zero_add,
      Nat.mod_mod]
  all_goals omega

theorem digits₁ (i j : ℕ) :
    base₁ i j / 6300 = i/5 ∧ base₁ i j % 28 = 0 ∧
    base₁ i j % 9 = j%3 ∧ base₁ i j % 25 = i%5 := by
  unfold base₁
  refine ⟨by omega, ?_, ?_, ?_⟩ <;>
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide), Nat.mul_mod 6300,
      Nat.add_mod (2800*(j%3)), Nat.mul_mod 2800, Nat.mul_mod 3276] <;>
    simp only [Nat.reduceMod, Nat.zero_mul, Nat.one_mul, Nat.zero_mod, Nat.add_zero,
      Nat.zero_add, Nat.mod_mod] <;> omega

theorem valid₀ (i j : ℕ) (hi : i < 15) : Base₀ (base₀ i j) := by
  unfold Base₀ k
  have h := digits₀ i j
  omega

theorem valid₁ (i j : ℕ) (hi : i < 35) : Base₁ (base₁ i j) := by
  unfold Base₁ k
  have hi' : i/5 < 7 := by omega
  have h := digits₁ i j
  omega

theorem residue₀ (i j : ℕ) (hj : j < 14) : enc₀ i j % 14 = j := by
  have h := digits₀ i j
  unfold enc₀ column k
  rw [if_neg (by omega)]
  omega

theorem residues : S₀.map (fun n => n % 14) = rounds 14 15 := by
  apply blocks_mod
  exact fun i _ j hj => residue₀ i j hj

theorem count_residue (r : ℕ) (hr : r < 14) :
    (S₀.map (fun n => n % 14)).count r = 15 := by
  rw [residues]
  suffices ∀ m, (rounds 14 m).count r = m from this 15
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [rounds, List.count_append, List.count_range, if_pos hr, ih, Nat.add_comm]

theorem multiples (n : ℕ) (hn : n ∈ S₁) : 14 ∣ n := by
  obtain ⟨i, _, j, _, rfl⟩ := (blocks_mem ..).mp hn
  have h := digits₁ i j
  unfold enc₁ column N k
  split <;> omega

/-- The second mask only needs to have constant multiplicity. -/
theorem level (x : SeqZ) (C : ℤ)
    (hu : ∀ n, maskAt S₀ x n = C) (hv : Flat S₁ x) : 14 ∣ C := by
  have hn : S₁ ≠ [] := by
    intro h
    have e := counts.2
    rw [h] at e
    exact absurd e (by decide)
  exact level_dvd S₀ S₁ x 14 15 C (.of_eq residues) hn multiples hu hv

theorem integerLevel (x : SeqZ) (C : ℤ)
    (hu : ∀ n, maskAt S₀ x n = C) (hv : ∀ n, maskAt S₁ x n = C) : 14 ∣ C :=
  level x C hu (fun n m => (hv n).trans (hv m).symm)

theorem column_inj {a b d e : ℕ} (ha : 4 ∣ a) (hb : 4 ∣ b)
    (h₁ : a < 4*k) (h₂ : b < 4*k) (hd : d < 3) (he : e < 3)
    (h : column a d = column b e) : a = b ∧ d = e := by
  unfold column N k at h
  unfold k at h₁ h₂
  split at h <;> split at h <;> omega

theorem both_nodup : S₀.Nodup ∧ S₁.Nodup := by
  constructor
  · apply blocks_nodup
    intro i hi j hj a ha b hb h
    have hu := (valid₀ i j hi).2.1
    have hv := (valid₀ a b ha).2.1
    have he := column_inj (d := j%2) (e := b%2) hu hv
      (valid₀ i j hi).1 (valid₀ a b ha).1 (by omega) (by omega) h
    have hx := (digits₀ i j).1
    rw [he.1] at hx
    have hy := (residue₀ i j hj).symm
    rw [h, residue₀ a b hb] at hy
    exact ⟨hx.symm.trans (digits₀ a b).1, hy⟩
  · apply blocks_nodup
    intro i hi j hj a ha b hb h
    have hu := (valid₁ i j hi).2.1
    have hv := (valid₁ a b ha).2.1
    have he := column_inj (d := 2*(j/3)) (e := 2*(b/3)) hu hv
      (valid₁ i j hi).1 (valid₁ a b ha).1 (by omega) (by omega) h
    have hx := digits₁ i j
    rw [he.1] at hx
    have hy := digits₁ a b
    omega

private theorem digits_inj {a b d : ℕ} (hq : a / d = b / d) (hr : a ≡ b [MOD d]) : a = b := by
  have e := Nat.mod_add_div a d
  rw [hq, show a%d = b%d from hr, Nat.mod_add_div] at e
  exact e.symm

theorem mem₀ (n : ℕ) :
    n ∈ S₀ ↔ ∃ b, Base₀ b ∧ ∃ d, (d = 0 ∨ d = 1) ∧ column b d = n := by
  rw [S₀, blocks_mem]
  constructor
  · rintro ⟨i, hi, j, _, rfl⟩
    exact ⟨_, valid₀ i j hi, j%2, by omega, rfl⟩
  · rintro ⟨b, ⟨hb,h4,h3,h5,h49⟩, d, hd, rfl⟩
    unfold k at hb
    let i := b/2940
    let j := (8*(b%49) + 7*d)%14
    have hj : j < 14 := by unfold j; omega
    have hj₂ : j%2 = d := by
      unfold j
      rw [Nat.mod_mod_of_dvd _ (by decide)]
      omega
    have hj₇ : j%7 = b%49 := by
      unfold j
      rw [Nat.mod_mod_of_dvd _ (by decide)]
      omega
    refine ⟨i, by unfold i; omega, j, hj, ?_⟩
    obtain ⟨hq,h60,h7⟩ := digits₀ i j
    have he : base₀ i j ≡ b [MOD 2940] := by
      apply (Nat.modEq_and_modEq_iff_modEq_mul (m := 60) (n := 49) (by decide)).mp
      refine ⟨?_, h7.trans hj₇⟩
      change base₀ i j % 60 = b % 60
      omega
    rw [enc₀, hj₂, digits_inj hq he]

private theorem packDigit {r d : ℕ} (x : ℕ) (hr : r < d) :
    (d*x + r) / d = x ∧ (d*x + r) % d = r := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hr]
  exact ⟨rfl, rfl⟩

set_option maxHeartbeats 450000 in
theorem mem₁ (n : ℕ) :
    n ∈ S₁ ↔ ∃ b, Base₁ b ∧ ∃ d, (d = 0 ∨ d = 2) ∧ column b d = n := by
  rw [S₁, blocks_mem]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨_, valid₁ i j hi, 2*(j/3), by omega, rfl⟩
  · rintro ⟨b, ⟨hb,h4,h9,h25,h7⟩, d, hd, rfl⟩
    unfold k at hb
    let i := 5*(b/6300) + b%25
    let j := 3*(d/2) + b%9
    have hd' : 2*(j/3) = d := by
      rw [show j/3 = d/2 from (packDigit _ h9).1]
      rcases hd with rfl | rfl <;> rfl
    have hi : i < 35 := by unfold i; omega
    have hj : j < 6 := by unfold j; omega
    refine ⟨i, hi, j, hj, ?_⟩
    obtain ⟨hq,h28,h3,h5⟩ := digits₁ i j
    have he : base₁ i j ≡ b [MOD 6300] := by
      apply (Nat.modEq_and_modEq_iff_modEq_mul (m := 252) (n := 25) (by decide)).mp
      refine ⟨(Nat.modEq_and_modEq_iff_modEq_mul (m := 28) (n := 9) (by decide)).mp
        ⟨?_, ?_⟩, ?_⟩
      · change base₁ i j % 28 = b % 28
        omega
      · exact h3.trans (packDigit _ h9).2
      · exact h5.trans (packDigit _ h25).2
    have hq' : base₁ i j / 6300 = b/6300 := hq.trans (packDigit _ h25).1
    rw [enc₁, hd', digits_inj hq' he]

/-- Sum in the cyclic group, preserving the multiplicities of the
representatives in B. Only positive q is used in the results. -/
def cyclicSum (q : ℕ) (s B : List ℕ) :=
  s.flatMap (fun a => B.map (fun b => (a+b)%q))

private def reflected (q : ℕ) (B : List ℕ) : SeqZ :=
  fun n => (B.countP (fun b => (n+b)%q == 0) : ℤ)

private theorem cyclicCount (q : ℕ) (s B : List ℕ) (n r : ℕ) (hr : r < q)
    (he : n+r ≡ 0 [MOD q]) :
    maskAt s (reflected q B) n = ((cyclicSum q s B).count r : ℤ) := by
  induction s with
  | nil => simp [maskAt, cyclicSum]
  | cons a s ih =>
    rw [maskAt, ih, cyclicSum, cyclicSum, List.flatMap_cons, List.count_append,
      Int.natCast_add]
    congr 1
    change (B.countP (fun b => (n+a+b)%q == 0) : ℤ) = _
    rw [List.count_eq_countP, List.countP_map]
    apply congrArg Int.ofNat
    apply List.countP_congr
    intro b _
    simp only [Function.comp_apply, beq_iff_eq, Nat.add_assoc]
    rw [← Nat.mod_eq_of_lt hr]
    constructor
    · intro h
      have h' : n+(a+b) ≡ 0 [MOD q] := by
        change (n+(a+b))%q = 0%q
        rw [h, Nat.zero_mod]
      exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl n) (h'.trans he.symm)
    · intro h
      have h' : a+b ≡ r [MOD q] := h
      exact Nat.modEq_zero_iff_dvd.mp ((h'.add_left n).trans he) |>
        Nat.mod_eq_zero_of_dvd

private theorem negative_residue {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ∃ r < q, n+r ≡ 0 [MOD q] := by
  refine ⟨(q-n%q)%q, Nat.mod_lt _ hq, ?_⟩
  apply ((Nat.mod_modEq (q-n%q) q).add_left n).trans
  apply ((Nat.mod_modEq n q).symm.add_right (q-n%q)).trans
  rw [Nat.add_sub_of_le (Nat.mod_lt _ hq).le]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)

/-- The finite cyclic cover in Proposition 3.1. The modulus need
only be positive, and B can have arbitrary repetitions. -/
theorem cyclic_level {q : ℕ} (hq : 0 < q) (B : List ℕ) (C : ℤ)
    (hu : ∀ r < q, ((cyclicSum q S₀ B).count r : ℤ) = C)
    (hv : ∀ r < q, ((cyclicSum q S₁ B).count r : ℤ) = C) : 14 ∣ C := by
  apply integerLevel (reflected q B)
  · intro n
    obtain ⟨r,hr,he⟩ := negative_residue hq n
    exact (cyclicCount q S₀ B n r hr he).trans (hu r hr)
  · intro n
    obtain ⟨r,hr,he⟩ := negative_residue hq n
    exact (cyclicCount q S₁ B n r hr he).trans (hv r hr)

/-- The two candidate corner gaps in units of 1/D. -/
theorem excludes_gaps {C : ℤ} (h : 14 ∣ C) : C ≠ (k : ℤ) ∧ C ≠ (k : ℤ) + 1 := by
  unfold k
  omega

end PlanarTiling.CompactMasks
