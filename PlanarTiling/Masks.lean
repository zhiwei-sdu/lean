import PlanarTiling.IntegerLevel
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.Nodup

/-! Exact CRT column masks for Sections 2 and 4. No reduction of a list
of four million candidates, no native evaluation, and no trusted data files. -/

namespace PlanarTiling.Masks
open IntegerLevel

def M : ℕ := 105
def R : ℕ := M^2
def k : ℕ := M^3
def N : ℕ := 4*k
def D : ℕ := 2*k

theorem parameters : R = 11025 ∧ k = 1157625 ∧ N = 4630500 ∧ D = 2315250 := by decide

/-- Consecutive blocks, one of each required residue per block. -/
def blocks (d : ℕ) (f : ℕ → ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | m+1 => ((List.range d).map (f m)) ++ blocks d f m

theorem blocks_length (d m : ℕ) (f : ℕ → ℕ → ℕ) : (blocks d f m).length = d*m := by
  induction m with
  | zero => simp [blocks]
  | succ m ih => simp [blocks, ih, Nat.mul_succ, Nat.add_comm]

theorem blocks_mem (d m n : ℕ) (f : ℕ → ℕ → ℕ) :
    n ∈ blocks d f m ↔ ∃ i < m, ∃ j < d, f i j = n := by
  induction m with
  | zero => simp [blocks]
  | succ m ih =>
    rw [blocks, List.mem_append, List.mem_map, ih]
    simp only [List.mem_range]
    constructor
    · rintro (h|⟨i,hi,h⟩)
      · exact ⟨m, by omega, h⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases he : i = m
      · subst i; exact Or.inl h
      · exact Or.inr ⟨i, by omega, h⟩

theorem blocks_nodup (d m : ℕ) (f : ℕ → ℕ → ℕ)
    (hf : ∀ i < m, ∀ j < d, ∀ a < m, ∀ b < d, f i j = f a b → i = a ∧ j = b) :
    (blocks d f m).Nodup := by
  induction m with
  | zero => simp [blocks]
  | succ m ih =>
    rw [blocks, List.nodup_append]
    refine ⟨List.Nodup.map_on ?_ List.nodup_range, ih ?_, ?_⟩
    · intro x hx y hy e
      exact (hf m (by omega) x (List.mem_range.mp hx) m (by omega) y (List.mem_range.mp hy) e).2
    · intro i hi j hj a ha b hb e
      exact hf i (by omega) j hj a (by omega) b hb e
    · intro x hx y hy e
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      obtain ⟨a,ha,b,hb,rfl⟩ := (blocks_mem ..).mp hy
      have := (hf m (by omega) j (List.mem_range.mp hj) a (by omega) b hb e).1
      omega

theorem blocks_mod (d m : ℕ) (f : ℕ → ℕ → ℕ)
    (hf : ∀ i < m, ∀ j < d, f i j % d = j) :
    (blocks d f m).map (fun n => n % d) = rounds d m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [blocks, List.map_append, List.map_map, rounds,
        ih (fun i hi => hf i (by omega))]
    have e : List.map ((fun n => n % d) ∘ f m) (List.range d) =
        List.map id (List.range d) :=
      List.map_congr_left fun j hj => hf m (by omega) j (List.mem_range.mp hj)
    rw [e, List.map_id]

/-- The defining conditions are residues in L₂,H₃,H₅,L₇ and H₂,L₃,L₅,H₇,
respectively. In particular S₁ takes the representative N instead of 0. -/
def In₀ (n : ℕ) : Prop := n < N ∧ n%4 < 2 ∧ n%3 = 0 ∧ n%5 = 0 ∧ n%49 < 7
def In₁ (n : ℕ) : Prop := 1 ≤ n ∧ n ≤ N ∧ n%2 = 0 ∧ n%9 < 3 ∧ n%25 < 5 ∧ n%7 = 0

def enc₀ (i j : ℕ) := 2940*(i/7) + ((2205*j + 540*(i%7))%2940)
def raw₁ (i j : ℕ) := 3150*(i/5) + ((2800*j + 126*(i%5))%3150)
def enc₁ (i j : ℕ) := if raw₁ i j = 0 then N else raw₁ i j

def S₀ := blocks 2 enc₀ 11025
def S₁ := blocks 3 enc₁ 7350

set_option maxHeartbeats 1000000 in
theorem enc₀_digits (i j : ℕ) (hj : j < 2) :
    enc₀ i j / 2940 = i/7 ∧ enc₀ i j % 15 = 0 ∧
    enc₀ i j % 4 = j ∧ enc₀ i j % 49 = i%7 := by
  unfold enc₀
  refine ⟨by omega, ?_, ?_, ?_⟩ <;>
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide), Nat.mul_mod 2940, Nat.add_mod (2205*j),
        Nat.mul_mod 2205, Nat.mul_mod 540] <;>
    simp only [Nat.reduceMod, Nat.zero_mul, Nat.one_mul, Nat.zero_mod, Nat.add_zero,
      Nat.zero_add, Nat.mod_mod] <;> omega

set_option maxHeartbeats 1000000 in
theorem raw₁_digits (i j : ℕ) (hj : j < 3) :
    raw₁ i j / 3150 = i/5 ∧ raw₁ i j % 14 = 0 ∧
    raw₁ i j % 9 = j ∧ raw₁ i j % 25 = i%5 := by
  unfold raw₁
  refine ⟨by omega, ?_, ?_, ?_⟩ <;>
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide), Nat.mul_mod 3150, Nat.add_mod (2800*j),
        Nat.mul_mod 2800, Nat.mul_mod 126] <;>
    simp only [Nat.reduceMod, Nat.zero_mul, Nat.one_mul, Nat.zero_mod, Nat.add_zero,
      Nat.zero_add, Nat.mod_mod] <;> omega

theorem bounds₀ (i j : ℕ) (hi : i < 11025) : enc₀ i j < N := by
  rw [parameters.2.2.1]; unfold enc₀; omega

theorem bounds₁ (i j : ℕ) (hi : i < 7350) : raw₁ i j < N := by
  rw [parameters.2.2.1]; unfold raw₁; omega

theorem normalize (i j : ℕ) (hi : i < 7350) : enc₁ i j % N = raw₁ i j := by
  unfold enc₁
  split
  · rename_i h; rw [Nat.mod_self, h]
  · exact Nat.mod_eq_of_lt (bounds₁ i j hi)

theorem both_nodup : S₀.Nodup ∧ S₁.Nodup := by
  constructor
  · apply blocks_nodup
    intro i hi j hj a ha b hb e
    have h := enc₀_digits i j hj
    rw [e] at h
    have g := enc₀_digits a b hb
    omega
  · apply blocks_nodup
    intro i hi j hj a ha b hb e
    have e' := congrArg (fun z => z%N) e
    change enc₁ i j % N = enc₁ a b % N at e'
    rw [normalize i j hi, normalize a b ha] at e'
    have h := raw₁_digits i j hj
    rw [e'] at h
    have g := raw₁_digits a b hb
    omega

theorem counts : S₀.length = 22050 ∧ S₁.length = 22050 := by
  unfold S₀ S₁
  rw [blocks_length, blocks_length]
  decide

private theorem packDigit {r d : ℕ} (x : ℕ) (hr : r < d) :
    (d*x + r) / d = x ∧ (d*x + r) % d = r := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hr]
  exact ⟨rfl, rfl⟩

private theorem digits_inj {a b d : ℕ} (hq : a / d = b / d) (hr : a ≡ b [MOD d]) : a = b := by
  have e := Nat.mod_add_div a d
  rw [hq, show a%d = b%d from hr, Nat.mod_add_div] at e
  exact e.symm

set_option maxHeartbeats 1000000 in
theorem mem₀ (n : ℕ) : n ∈ S₀ ↔ In₀ n := by
  rw [S₀, blocks_mem]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    obtain ⟨_, h, r, s⟩ := enc₀_digits i j hj
    exact ⟨bounds₀ _ _ hi, by omega, by omega, by omega, by omega⟩
  · rintro ⟨hn,h4,h3,h5,h49⟩
    rw [parameters.2.2.1] at hn
    let i := 7*(n/2940) + n%49
    have hi : i < 11025 := by unfold i; omega
    refine ⟨i, hi, n%4, h4, ?_⟩
    obtain ⟨hq,h15,hj,hy⟩ := enc₀_digits i (n%4) h4
    have h : enc₀ i (n%4) ≡ n [MOD 2940] := by
      apply (Nat.modEq_and_modEq_iff_modEq_mul (m := 60) (n := 49) (by decide)).mp
      refine ⟨(Nat.modEq_and_modEq_iff_modEq_mul (m := 15) (n := 4) (by decide)).mp ⟨?_, hj⟩, ?_⟩
      · change _ % 15 = n%15; omega
      · exact hy.trans (packDigit _ h49).2
    exact digits_inj (hq.trans (packDigit _ h49).1) h

set_option maxHeartbeats 1000000 in
theorem mem₁ (n : ℕ) : n ∈ S₁ ↔ In₁ n := by
  rw [S₁, blocks_mem]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    have b := bounds₁ i j hi
    have h := raw₁_digits i j hj
    unfold In₁ enc₁
    rw [parameters.2.2.1] at b ⊢
    split <;> omega
  · rintro ⟨h0,hn,h2,h9,h25,h7⟩
    rw [parameters.2.2.1] at hn
    let z := n % 4630500
    have hz : z < 4630500 := by unfold z; omega
    have hz9 : z%9 < 3 := by unfold z; rw [Nat.mod_mod_of_dvd _ (by decide)]; exact h9
    have hz25 : z%25 < 5 := by unfold z; rw [Nat.mod_mod_of_dvd _ (by decide)]; exact h25
    have hz14 : z%14 = 0 := by unfold z; rw [Nat.mod_mod_of_dvd _ (by decide)]; omega
    let i := 5*(z/3150) + z%25
    have hi : i < 7350 := by unfold i; omega
    refine ⟨i, hi, z%9, hz9, ?_⟩
    obtain ⟨hq,h14,hj,hy⟩ := raw₁_digits i (z%9) hz9
    have h : raw₁ i (z%9) ≡ z [MOD 3150] := by
      apply (Nat.modEq_and_modEq_iff_modEq_mul (m := 126) (n := 25) (by decide)).mp
      refine ⟨(Nat.modEq_and_modEq_iff_modEq_mul (m := 14) (n := 9) (by decide)).mp
        ⟨h14.trans hz14.symm, hj⟩, ?_⟩
      exact hy.trans (packDigit _ hz25).2
    have e : raw₁ i (z%9) = z := digits_inj (hq.trans (packDigit _ hz25).1) h
    rw [enc₁, e, parameters.2.2.1]
    change (if n % 4630500 = 0 then 4630500 else n % 4630500) = n
    rcases Nat.eq_or_lt_of_le hn with he | hl
    · rw [he, Nat.mod_self, if_pos rfl]
    · rw [Nat.mod_eq_of_lt hl, if_neg (Nat.ne_of_gt h0)]

/-- Lemma 4.1 specialized to the manuscript, after integrating the two
tiling identities over one vertical period along one good horizontal orbit. -/
theorem integerLevel (x : SeqZ) (C : ℤ)
    (hu : ∀ n, maskAt S₀ x n = C) (hv : ∀ n, maskAt S₁ x n = C) : 6 ∣ C := by
  apply divSix S₀ S₁ x C 11025 7350 _ _ _ _ _ _ hu hv
  · intro h; have e := counts.1; rw [h] at e; exact absurd e (by decide)
  · intro h; have e := counts.2; rw [h] at e; exact absurd e (by decide)
  · apply List.Perm.of_eq
    apply blocks_mod
    intro i _ j hj
    have h := (enc₀_digits i j hj).2.2.1
    omega
  · apply List.Perm.of_eq
    apply blocks_mod
    intro i hi j hj
    have h := (raw₁_digits i j hj).2.2.1
    unfold enc₁
    rw [parameters.2.2.1]
    split <;> omega
  · intro n hn; exact Nat.dvd_of_mod_eq_zero ((mem₀ n).mp hn).2.2.1
  · intro n hn; exact Nat.dvd_of_mod_eq_zero ((mem₁ n).mp hn).2.2.1

end PlanarTiling.Masks
