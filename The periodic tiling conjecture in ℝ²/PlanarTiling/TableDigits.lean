import PlanarTiling.TableCells

/-! Arithmetic for the four CRT coordinates, with arbitrary integer lifts. -/
namespace PlanarTiling.Table

def I (u : ℤ) := u%9/3
def J (u : ℤ) := u%25/5
def Y (u : ℤ) := u%49/7
def R (h : ℤ) := 5*(h%3)+h%5
def F (w h : ℤ) := if R h = 0 then Y h else Y w

theorem I_bound (x : ℤ) : 0 ≤ I x ∧ I x < 3 := by unfold I; omega
theorem J_bound (x : ℤ) : 0 ≤ J x ∧ J x < 5 := by unfold J; omega
theorem Y_bound (x : ℤ) : 0 ≤ Y x ∧ Y x < 7 := by unfold Y; omega
theorem R_bound (x : ℤ) : 0 ≤ R x ∧ R x < 15 := by unfold R; omega
theorem F_bound (w h : ℤ) : 0 ≤ F w h ∧ F w h < 7 := by
  unfold F; split <;> apply Y_bound

theorem I_decomp (x : ℤ) : x%9 = 3*I x + x%3 := by
  have h := Int.emod_emod_of_dvd x (show (3:ℤ) ∣ 9 by decide)
  unfold I
  omega

theorem J_decomp (x : ℤ) : x%25 = 5*J x + x%5 := by
  have h := Int.emod_emod_of_dvd x (show (5:ℤ) ∣ 25 by decide)
  unfold J
  omega

theorem Y_decomp (x : ℤ) : x%49 = 7*Y x + x%7 := by
  have h := Int.emod_emod_of_dvd x (show (7:ℤ) ∣ 49 by decide)
  unfold Y
  omega

theorem R_eq {x y : ℤ} : R x = R y ↔ x%3 = y%3 ∧ x%5 = y%5 := by
  unfold R
  omega

theorem R_zero {x : ℤ} : R x = 0 ↔ x%3 = 0 ∧ x%5 = 0 := by
  unfold R
  omega

theorem not0 {m : ℤ} : ¬ Allowed false m ↔ R m ≠ 0 ∨ Y m ≠ 0 := by
  simp only [Allowed, Bool.false_eq_true, ite_false, ne_eq, R_zero]
  unfold Y
  omega

theorem not1 {m : ℤ} : ¬ Allowed true m ↔ Cell.active (m%7) (I m) (J m) := by
  simp only [Allowed, ite_true, Cell.active, I, J]
  omega

theorem pack {a b : ℤ} (h4 : a%4 = b%4) (h9 : a%9 = b%9)
    (h25 : a%25 = b%25) (h49 : a%49 = b%49) : a%44100 = b%44100 := by
  exact (Int.modEq_and_modEq_iff_modEq_mul (m:=4) (n:=11025) (by decide)).mp ⟨h4,
    (Int.modEq_and_modEq_iff_modEq_mul (m:=9) (n:=1225) (by decide)).mp ⟨h9,
    (Int.modEq_and_modEq_iff_modEq_mul (m:=25) (n:=49) (by decide)).mp ⟨h25,h49⟩⟩⟩

theorem join_mod (u v : ℕ) (a b : ℤ) (hu : 0 < u) (hv : 0 < v) (h : u.Coprime v) :
    ∃ x : ℤ, x ≡ a [ZMOD u] ∧ x ≡ b [ZMOD v] := by
  obtain ⟨x,hx,hy⟩ := Nat.chineseRemainder h (a%u).toNat (b%v).toNat
  refine ⟨x,?_,?_⟩
  · change (x:ℤ)%u = a%u
    rw [← Int.natCast_emod,show x%u = (a%u).toNat%u from hx,Int.natCast_emod,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_emod]
  · change (x:ℤ)%v = b%v
    rw [← Int.natCast_emod,show x%v = (b%v).toNat%v from hy,Int.natCast_emod,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_emod]

theorem crt (a b c d : ℤ) :
    ∃ h : ℤ, h%4 = a%4 ∧ h%9 = b%9 ∧ h%25 = c%25 ∧ h%49 = d%49 := by
  obtain ⟨u,h1,h2⟩ := join_mod 4 9 a b (by decide) (by decide) (by decide)
  obtain ⟨v,h3,h4⟩ := join_mod 25 49 c d (by decide) (by decide) (by decide)
  obtain ⟨w,h5,h6⟩ := join_mod 36 1225 u v (by decide) (by decide) (by decide)
  exact ⟨w, (h5.of_dvd (show (4:ℤ) ∣ 36 by decide)).trans h1,
    (h5.of_dvd (show (9:ℤ) ∣ 36 by decide)).trans h2,
    (h6.of_dvd (show (25:ℤ) ∣ 1225 by decide)).trans h3,
    (h6.of_dvd (show (49:ℤ) ∣ 1225 by decide)).trans h4⟩

def Entry (x w₀ w₁ : ℤ) : Prop :=
  Cell.enc (I w₀) (J w₀) (x%2) ((w₀-w₁)%7) (I w₁) (J w₁) (x%4/2)
    (R (w₀-w₁)) (F w₀ (w₀-w₁))

theorem entry_congr {x x' y y' z z' : ℤ} (h : x%4=x'%4) (i : y%11025=y'%11025)
    (j : z%11025=z'%11025) : Entry x y z ↔ Entry x' y' z' := by
  have hi : y ≡ y' [ZMOD 11025] := i
  have hj : z ≡ z' [ZMOD 11025] := j
  have ht := hi.sub hj
  unfold Entry I J F Y R
  rw [h, show x%2=x'%2 from Int.ModEq.of_dvd (show (2:ℤ) ∣ 4 by decide) h,
    show y%9=y'%9 from hi.of_dvd (by decide),show y%25=y'%25 from hi.of_dvd (by decide),
    show y%49=y'%49 from hi.of_dvd (by decide),show z%9=z'%9 from hj.of_dvd (by decide),
    show z%25=z'%25 from hj.of_dvd (by decide),
    show (y-z)%3=(y'-z')%3 from ht.of_dvd (by decide),
    show (y-z)%5=(y'-z')%5 from ht.of_dvd (by decide),
    show (y-z)%7=(y'-z')%7 from ht.of_dvd (by decide),
    show (y-z)%49=(y'-z')%49 from ht.of_dvd (by decide)]

end PlanarTiling.Table
