import PlanarTiling.Plane
import PlanarTiling.Masks

/-! The label argument of Section 4. The two inputs still needed from the
continuous tiling are made explicit as OrbitData and EdgeData. -/

noncomputable section
open Set
namespace PlanarTiling
open Masks IntegerLevel

def alpha : ℝ := Real.sqrt 2 / 2
def beta : ℝ := alpha / ((D : ℝ)*N)

/-- The two components of a section are specified by their cell indices. -/
def parityDigit (n : ℕ) : ℕ := if n%4 = 0 then 0 else 1
def smallDigit (t : Bool) (n : ℕ) : ℕ := if t then n%k else 0
def cell (t : Bool) (n : ℕ) : ℕ :=
  let b := smallDigit t n
  if b%2 = parityDigit n then b else b+k
def cell' (t : Bool) (n : ℕ) : ℕ := (cell t n + k + 1) % D

theorem cell_crt (t : Bool) (n : ℕ) :
    cell t n < D ∧ cell t n % 2 = parityDigit n ∧ cell t n % k = smallDigit t n := by
  have hb : smallDigit t n < k := by
    unfold smallDigit
    rw [parameters.2.1]
    split <;> omega
  have ha : parityDigit n < 2 := by unfold parityDigit; split <;> omega
  simp only [cell, parameters.2.1, parameters.2.2.2] at hb ⊢
  split <;> omega

theorem cell_prime_crt (t : Bool) (n : ℕ) :
    cell' t n < D ∧ cell' t n % 2 = parityDigit n ∧
    cell' t n % k = (smallDigit t n + 1) % k := by
  have a := (cell_crt t n).2
  unfold cell'
  rw [parameters.2.1, parameters.2.2.2]
  rw [parameters.2.1] at a
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.mod_mod_of_dvd _ (by decide)]; omega
  · rw [Nat.mod_mod_of_dvd _ (by decide)]
    have h : (cell t n + 1157625 + 1) % 1157625 =
             (cell t n % 1157625 + 1) % 1157625 := by omega
    rw [h, a.2]

def height (t : Bool) : ℝ := if t then 1 else 0

/-- Equation (2.2), with (2.1) used for the vertical section. -/
def sectionSet (t : Bool) (n : ℕ) : Set ℝ :=
  Ico ((cell t n : ℝ)/D + beta*n) (((cell t n : ℝ)+1)/D) ∪
  Ico ((cell' t n : ℝ)/D) ((cell' t n : ℝ)/D + beta*n)

def cols (t : Bool) : List ℕ := if t then S₁ else S₀

def cut (t : Bool) : Set ℝ := if t then Ico alpha 1 else Ico 0 alpha

def starTile : Region :=
  {x | ∃ t : Bool, ∃ n ∈ cols t, x.1 - n ∈ cut t ∧ x.2 - height t ∈ sectionSet t n}

theorem last_column : N ∈ cols true ∧ N ∉ cols false ∧
    cell true N = 0 ∧ cell' true N = k+1 := by
  change N ∈ S₁ ∧ N ∉ S₀ ∧ _
  rw [mem₀, mem₁]
  unfold In₀ In₁
  decide

theorem col_le {t : Bool} {n : ℕ} (h : n ∈ cols t) : n ≤ N := by
  cases t with
  | false => exact Nat.le_of_lt ((mem₀ n).mp h).1
  | true => exact ((mem₁ n).mp h).2.1

/-- On an orbit where all vertical counting equations hold, m gives the
integer counts at x, x-1, x-2, ... . -/
def OrbitData (Λ : Region) : Prop :=
  ∀ h : ℝ, 0 < h → Period Λ (0,h) →
    ∃ m : SeqZ, ∀ n,
      (maskAt S₀ m n : ℝ) = D*h ∧ (maskAt S₁ m n : ℝ) = D*h

theorem level_of_orbit {Λ : Region} (ho : OrbitData Λ)
    {h : ℝ} (hp : 0 < h) (hper : Period Λ (0,h)) :
    ∃ C : ℤ, (C : ℝ) = D*h ∧ 6 ∣ C := by
  obtain ⟨m,hm⟩ := ho h hp hper
  refine ⟨maskAt S₀ m 0, (hm 0).1, integerLevel m _ ?_ ?_⟩
  · intro n; exact_mod_cast ((hm n).1.trans (hm 0).1.symm)
  · intro n; exact_mod_cast ((hm n).2.trans (hm 0).1.symm)

abbrev Edge := Bool × ℕ × Bool

def rate (r : ℝ) (b : Bool) := if b then r+1 else r
def label (r : ℝ) (e : Edge) : ℝ := rate r e.2.2 * e.2.1

theorem extreme_rate (r : ℝ) :
    ∃ b, 0 < |rate r b| ∧ ∀ c, |rate r c| ≤ |rate r b| := by
  rcases le_total |r| |r+1| with h | h
  · refine ⟨true, ?_, ?_⟩
    · change 0 < |r+1|
      exact abs_pos.mpr (by intro e; rw [e, abs_zero] at h
                            have h' := abs_eq_zero.mp (le_antisymm h (abs_nonneg r))
                            linarith)
    · intro c; cases c; exact h; exact le_rfl
  · refine ⟨false, ?_, ?_⟩
    · change 0 < |r|
      exact abs_pos.mpr (by intro e; rw [e, abs_zero] at h; norm_num at h)
    · intro c; cases c; exact le_rfl; exact h

theorem label_unique (r : ℝ) (b : Bool) (hb : 0 < |rate r b|)
    (maximal : ∀ c, |rate r c| ≤ |rate r b|) (e : Edge)
    (he : e.2.1 ∈ cols e.1) (hl : label r e = label r (true,N,b)) :
    e = (true,N,b) := by
  obtain ⟨t,n,c⟩ := e
  change n ∈ cols t at he
  change rate r c * (n : ℝ) = rate r b * (N : ℝ) at hl
  have hn : n = N := by
    refine (col_le he).eq_or_lt.resolve_right ?_
    intro hlt
    have h' : (n : ℝ) < N := by exact_mod_cast hlt
    have a := congrArg abs hl
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
        abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N)] at a
    exact (ne_of_lt (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (maximal c) (Nat.cast_nonneg n))
      (mul_lt_mul_of_pos_left h' hb))) a
  subst n
  have ht : t = true := by
    cases t
    · exact False.elim (last_column.2.1 he)
    · rfl
  have hnz : (N : ℝ) ≠ 0 := by rw [parameters.2.2.1]; norm_num
  have hcb := mul_right_cancel₀ hnz hl
  have eq : c = b := by cases c <;> cases b <;> simp [rate] at hcb ⊢
  rw [eq,ht]

/-- The signed endpoints in the table in Section 4, before applying
the sign of the corresponding template. -/
def posEnd (t : Bool) (n : ℕ) (b : Bool) : ℝ :=
  height t + if b then (cell t n : ℝ)/D + beta*n else (cell' t n : ℝ)/D

def negEnd (t : Bool) (n : ℕ) (b : Bool) : ℝ :=
  height t + if b then (cell' t n : ℝ)/D + beta*n else ((cell t n : ℝ)+1)/D

open Classical in
def jump (Λ : Region) (x : Plane) (e : Edge) : ℤ :=
  (if x - ((e.2.1 : ℝ),posEnd e.1 e.2.1 e.2.2) ∈ Λ then 1 else 0) -
  (if x - ((e.2.1 : ℝ),negEnd e.1 e.2.1 e.2.2) ∈ Λ then 1 else 0)

/-- Required geometric input, after differentiating and separating the
label fibers. This definition does not assert that any period exists. -/
def EdgeData (Λ : Region) : Prop :=
  ∃ (r : ℝ) (s : Finset Edge),
    (∀ e, e ∈ s ↔ e.2.1 ∈ cols e.1) ∧
    ∀ (z : ℝ) (x : Plane),
      ∑ e ∈ s, (if label r e = z then
        (if e.1 then jump Λ x e else -jump Λ x e) else 0) = 0

theorem period_of_jump {Λ : Region} (t : Bool) (n : ℕ) (b : Bool)
    (hz : ∀ x, jump Λ x (t,n,b) = 0) :
    Period Λ (0,negEnd t n b - posEnd t n b) := by
  classical
  intro x
  have h := hz (x + ((n : ℝ),negEnd t n b))
  have a : x + ((n : ℝ),negEnd t n b) - ((n : ℝ),posEnd t n b) =
      x + (0,negEnd t n b - posEnd t n b) := by
    rw [add_sub_assoc]; simp [Prod.mk_sub_mk]
  simp only [jump, add_sub_cancel_right, a] at h
  split_ifs at h <;> simp_all

theorem last_pair {Λ : Region} (he : EdgeData Λ) :
    ∃ b : Bool, ∀ x, jump Λ x (true,N,b) = 0 := by
  obtain ⟨r,s,hs,hsum⟩ := he
  obtain ⟨b,hb,hm⟩ := extreme_rate r
  refine ⟨b, fun x => ?_⟩
  have eq := hsum (label r (true,N,b)) x
  rw [Finset.sum_eq_single (true,N,b)] at eq
  · simpa using eq
  · intro e hene hne
    exact if_neg (fun h => hne (label_unique r b hb hm e ((hs e).mp hene) h))
  · intro h; exact False.elim (h ((hs _).mpr last_column.1))

theorem forbidden_period {Λ : Region} (he : EdgeData Λ) :
    ∃ h : ℝ, 0 < h ∧ Period Λ (0,h) ∧
      ((D : ℝ)*h = k ∨ (D : ℝ)*h = (k : ℝ)+1) := by
  obtain ⟨b,hb⟩ := last_pair he
  have p := period_of_jump true N b hb
  have c := last_column.2.2
  cases b
  · have pp := p.neg
    have eq : -(0,negEnd true N false - posEnd true N false) =
        ((0 : ℝ), (k : ℝ)/D) := by
      simp only [negEnd, posEnd, c.1, c.2, parameters.2.1, parameters.2.2.2]
      ext <;> norm_num
    rw [eq] at pp
    refine ⟨_, ?_, pp, Or.inl ?_⟩ <;> rw [parameters.2.1, parameters.2.2.2] <;> norm_num
  · have eq : negEnd true N true - posEnd true N true = ((k : ℝ)+1)/D := by
      simp [negEnd, posEnd, c.1, c.2]
    rw [eq] at p
    refine ⟨_, ?_, p, Or.inr ?_⟩ <;> rw [parameters.2.1, parameters.2.2.2] <;> norm_num

/-- The contradiction is independent of the centers used to build a tiling. -/
theorem period_contradiction {Λ : Region} (ho : OrbitData Λ) (he : EdgeData Λ) : False := by
  obtain ⟨h,hp,hper,ha⟩ := forbidden_period he
  obtain ⟨C,hC,hd⟩ := level_of_orbit ho hp hper
  rw [← hC, parameters.2.1] at ha
  have : C = 1157625 ∨ C = 1157626 := by
    rcases ha with ha|ha
    · left; exact_mod_cast ha
    · right; norm_num at ha; exact_mod_cast ha
  omega

def GeometricReduction (Ω : Region) : Prop :=
  ∀ Λ, Covers Ω Λ → Full Λ → OrbitData Λ ∧ EdgeData Λ

theorem no_full_of_reduction {Ω : Region} (h : GeometricReduction Ω) :
    ∀ Λ, Covers Ω Λ → ¬ Full Λ := by
  intro Λ hΛ hf
  exact period_contradiction (h Λ hΛ hf).1 (h Λ hΛ hf).2

end PlanarTiling
