import Std

/-! The integer part of Lemma 4.1. Sample along x, x-1, x-2, ...
so all indices are natural. A mask is a list, with multiplicities.
An equidistributed mask is a permutation of complete rounds modulo d. -/

namespace PlanarTiling.IntegerLevel

abbrev SeqZ := Nat → Int

def maskAt : List Nat → SeqZ → SeqZ
  | [], _, _ => 0
  | a :: s, x, n => x (n+a) + maskAt s x n

def window : Nat → SeqZ → SeqZ
  | 0, _, _ => 0
  | k+1, x, n => window k x n + x (n+k)

def Flat (v : List Nat) (x : SeqZ) : Prop :=
  ∀ n m, maskAt v x n = maskAt v x m

def rounds (d : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => List.range d ++ rounds d k

variable {v : List Nat} {x y : SeqZ}

theorem zero_mask (s : List Nat) (n : Nat) : maskAt s (fun _ => 0) n = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [maskAt, ih]

theorem zero_window (d n : Nat) : window d (fun _ => 0) n = 0 := by
  induction d with
  | zero => rfl
  | succ k ih => simp [window, ih]

theorem flat_zero (v : List Nat) : Flat v (fun _ => 0) := by
  intro n m
  rw [zero_mask, zero_mask]

theorem mask_add (s : List Nat) (x y : SeqZ) (n : Nat) :
    maskAt s (fun i => x i + y i) n = maskAt s x n + maskAt s y n := by
  induction s with
  | nil => simp [maskAt]
  | cons a s ih => simp only [maskAt, ih]; omega

theorem flat_add (u : Flat v x) (w : Flat v y) : Flat v (fun i => x i + y i) := by
  intro n m
  rw [mask_add, mask_add, u n m, w n m]

theorem window_add (d : Nat) (x y : SeqZ) (n : Nat) :
    window d (fun i => x i + y i) n = window d x n + window d y n := by
  induction d with
  | zero => simp [window]
  | succ k ih => simp only [window, ih]; omega

def diffAt (x : SeqZ) (r : Nat) : SeqZ := fun n => x (n+r+1) - x (n+r)

theorem mask_diff (s : List Nat) (x : SeqZ) (r n : Nat) :
    maskAt s (diffAt x r) n = maskAt s x (n+r+1) - maskAt s x (n+r) := by
  induction s with
  | nil => simp [maskAt]
  | cons a s ih =>
    simp only [maskAt, ih]
    unfold diffAt
    rw [show n+a+r+1 = n+r+1+a by omega, show n+a+r = n+r+a by omega]
    omega

theorem flat_diff (u : Flat v x) (r : Nat) : Flat v (diffAt x r) := by
  intro n m
  rw [mask_diff, mask_diff, u (n+r+1) (n+r), u (m+r+1) (m+r)]
  omega

theorem window_diff (d : Nat) (x : SeqZ) (r n : Nat) :
    window d (diffAt x r) n = x (n+r+d) - x (n+r) := by
  induction d with
  | zero => simp [window]
  | succ k ih =>
    rw [window, ih]
    unfold diffAt
    rw [show n+k+r = n+r+k by omega, show n+r+k.succ = n+r+k+1 by omega]
    omega

/-- Replacing a shift by its residue changes the sequence by a window of
differences. Each difference still has constant convolution against v. -/
theorem step (d r q : Nat) (hx : Flat v x) :
    ∃ z : SeqZ, Flat v z ∧ ∀ n, x (n+(r+d*q)) = x (n+r) + window d z n := by
  induction q with
  | zero =>
    refine ⟨fun _ => 0, flat_zero v, fun n => ?_⟩
    simp [zero_window]
  | succ q ih =>
    obtain ⟨z, hz, he⟩ := ih
    refine ⟨fun i => z i + diffAt x (r+d*q) i, flat_add hz (flat_diff hx _), fun n => ?_⟩
    rw [window_add, window_diff, Nat.mul_succ, show n+(r+(d*q+d)) = n+(r+d*q)+d by omega]
    have h := he n
    omega

theorem reduce_mask (s : List Nat) (d : Nat) (hx : Flat v x) :
    ∃ z : SeqZ, Flat v z ∧ ∀ n,
      maskAt s x n = maskAt (s.map (fun u => u % d)) x n + window d z n := by
  induction s with
  | nil =>
    refine ⟨fun _ => 0, flat_zero v, fun n => ?_⟩
    simp [zero_window, maskAt]
  | cons a s ih =>
    obtain ⟨z, hz, he⟩ := ih
    obtain ⟨w, hw, hw'⟩ := step d (a%d) (a/d) hx
    refine ⟨fun i => w i + z i, flat_add hw hz, fun n => ?_⟩
    have hw'' := hw' n
    rw [Nat.mod_add_div] at hw''
    rw [List.map_cons, maskAt, maskAt, he n, hw'', window_add]
    omega

theorem mask_append (u s : List Nat) (x : SeqZ) (n : Nat) :
    maskAt (u ++ s) x n = maskAt u x n + maskAt s x n := by
  induction u with
  | nil => simp [maskAt]
  | cons a u ih => simp only [List.cons_append, maskAt, ih]; omega

theorem mask_range (d : Nat) (x : SeqZ) (n : Nat) :
    maskAt (List.range d) x n = window d x n := by
  induction d with
  | zero => rfl
  | succ d ih => simp [List.range_succ, mask_append, ih, maskAt, window]

theorem mask_rounds (d k : Nat) (hx : Flat v x) :
    ∃ z : SeqZ, Flat v z ∧ ∀ n, maskAt (rounds d k) x n = window d z n := by
  induction k with
  | zero =>
    refine ⟨fun _ => 0, flat_zero v, fun n => ?_⟩
    simp [maskAt, rounds, zero_window]
  | succ k ih =>
    obtain ⟨z,hz,he⟩ := ih
    refine ⟨fun i => x i + z i, flat_add hx hz, fun n => ?_⟩
    rw [rounds, mask_append, mask_range, he, window_add]

theorem mask_perm {u s : List Nat} (p : List.Perm u s) (x : SeqZ) (n : Nat) :
    maskAt u x n = maskAt s x n := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [maskAt, ih]
  | swap a b t => simp only [maskAt]; omega
  | trans p q h k => exact h.trans k

theorem slide (d : Nat) (z : SeqZ) (n : Nat) :
    window d z (n+1) + z n = window d z n + z (n+d) := by
  induction d with
  | zero => simp [window]
  | succ k ih =>
    rw [window, window, show n+1+k = n+(k+1) by omega]
    omega

theorem multiples {d : Nat} {z : SeqZ} (hp : ∀ n, z (n+d) = z n)
    {a : Nat} (ha : d ∣ a) (n : Nat) : z (n+a) = z n := by
  obtain ⟨k, rfl⟩ := ha
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hp, ih]

theorem periodic_mask {d : Nat} {z : SeqZ} (hp : ∀ n, z (n+d) = z n)
    (s : List Nat) (hs : ∀ a ∈ s, d ∣ a) (n : Nat) :
    maskAt s z n = (s.length : Int) * z n := by
  induction s with
  | nil => simp [maskAt]
  | cons a s ih =>
    have ha := hs a (by simp)
    rw [maskAt, multiples hp ha, ih (fun b hb => hs b (by simp [hb]))]
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

theorem window_const (d : Nat) (w : Int) (n : Nat) :
    window d (fun _ => w) n = (d : Int) * w := by
  induction d with
  | zero => simp [window]
  | succ k ih => simp [window, ih, Int.add_mul]

theorem level_dvd (s v : List Nat) (x : SeqZ) (d k : Nat) (C : Int)
    (hperm : List.Perm (s.map (fun u => u % d)) (rounds d k))
    (hv : v ≠ []) (hs : ∀ a ∈ v, d ∣ a)
    (hc : ∀ n, maskAt s x n = C) (hx : Flat v x) : (d : Int) ∣ C := by
  obtain ⟨y, fy, hy⟩ := mask_rounds d k hx
  obtain ⟨w, fw, hw⟩ := reduce_mask s d hx
  let z : SeqZ := fun i => y i + w i
  have fz : Flat v z := flat_add fy fw
  have hb : ∀ n, window d z n = C := by
    intro n
    have h := hc n
    rw [hw n, mask_perm hperm, hy n, ← window_add] at h
    exact h
  have hp : ∀ n, z (n+d) = z n := by
    intro n
    have h := slide d z n
    rw [hb, hb] at h
    omega
  have he : z = fun _ => z 0 := by
    funext n
    have h := fz n 0
    rw [periodic_mask hp v hs, periodic_mask hp v hs] at h
    have hlen : (v.length : Int) ≠ 0 := by
      have : v.length ≠ 0 := fun e => hv (List.length_eq_zero_iff.mp e)
      omega
    exact Int.eq_of_mul_eq_mul_left hlen h
  refine ⟨z 0, ?_⟩
  calc
    C = window d z 0 := (hb 0).symm
    _ = window d (fun _ => z 0) 0 := congrArg (fun g => window d g 0) he
    _ = (d : Int) * z 0 := window_const _ _ _

theorem divSix (u v : List Nat) (x : SeqZ) (C : Int) (j k : Nat)
    (hu : u ≠ []) (hv : v ≠ [])
    (pu : List.Perm (u.map (fun a => a % 2)) (rounds 2 j))
    (pv : List.Perm (v.map (fun a => a % 3)) (rounds 3 k))
    (eu : ∀ a ∈ u, 3 ∣ a) (ev : ∀ a ∈ v, 2 ∣ a)
    (cu : ∀ n, maskAt u x n = C) (cv : ∀ n, maskAt v x n = C) : 6 ∣ C := by
  have hb := level_dvd u v x 2 j C pu hv ev cu (fun n m => (cv n).trans (cv m).symm)
  have hc := level_dvd v u x 3 k C pv hu eu cv (fun n m => (cu n).trans (cu m).symm)
  omega

end PlanarTiling.IntegerLevel
