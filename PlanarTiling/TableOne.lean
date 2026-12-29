import PlanarTiling.TableDigits

/-! Appendix A, Step 4, table 1. The output determines the first
nonzero centered residue, even when the low digits have carries. -/
namespace PlanarTiling.Table
open Cell

def Hit₁ (m w h : ℤ) : Prop :=
  (m-h)%2 = 0 ∧ (m-h)%9 < 3 ∧ (m-h)%25 < 5 ∧ (m-h)%7 = 0 ∧ Entry h (w+h) w

def tag₁ (m w : ℤ) := Cell.label (m%2) (m%7) (I m) (I w) (J w)
def index₁ (m w : ℤ) := slot (m%2) (m%7) (I m) (J m) (I w) (J w)
def shift₁ (m : ℤ) := m%2 + 2 * side (m%7) (I m) (J m)

theorem side_bound (l s u : ℤ) : 0 ≤ side l s u ∧ side l s u < 2 := by
  unfold side sign
  split_ifs <;> omega

theorem hit₁_aux3 (m w h : ℤ) (ha : (m-h)%9 < 3) (hz : h%3 = 0) :
    (I (w+h) - I w)%3 = I m := by
  have eq : (m-h)%9 = m%3 := by
    have h0 := Int.emod_emod_of_dvd (m-h) (show (3:ℤ) ∣ 9 by decide)
    rw [Int.emod_eq_of_lt (by omega) ha] at h0
    omega
  have eq' : (w+h)%3 = w%3 := by omega
  have hh := I_decomp (w+h)
  have hw := I_decomp w
  have hm := I_decomp m
  have h0 := I_bound m
  omega

theorem hit₁_aux5 (m w h : ℤ) (ha : (m-h)%25 < 5) (hz : h%5 = 0) :
    (J (w+h) - J w)%5 = J m := by
  have eq : (m-h)%25 = m%5 := by
    have h0 := Int.emod_emod_of_dvd (m-h) (show (5:ℤ) ∣ 25 by decide)
    rw [Int.emod_eq_of_lt (by omega) ha] at h0
    omega
  have eq' : (w+h)%5 = w%5 := by omega
  have hh := J_decomp (w+h)
  have hw := J_decomp w
  have hm := J_decomp m
  have h0 := J_bound m
  omega

/-- Replace the actual high-digit differences by the output digits.
Only the first nonzero component is used by the direction rule. -/
theorem read₁ {m w h : ℤ} (ha : (m-h)%9 < 3) (hb : (m-h)%25 < 5)
    (hx : h%2 = m%2) (hl : h%7 = m%7) :
    Entry h (w+h) w ↔ ¬ Allowed true m ∧ h%4 = shift₁ m ∧
      R h = tag₁ m w ∧ F (w+h) h = index₁ m w := by
  let s := (I (w+h)-I w)%3
  let u := (J (w+h)-J w)%5
  have hc (hd : R h = Cell.label (m%2) (m%7) s (I w) (J w) ∨ R h = tag₁ m w) :
      (m%7 = 0 → s = I m) ∧ (m%7 = 0 → s = 0 → u = J m) := by
    by_cases he : m%7 = 0
    · unfold tag₁ Cell.label at hd
      simp only [he,ne_eq,not_true_eq_false,ite_false] at hd
      have hs : s = I m := by
        apply hit₁_aux3 _ _ _ ha
        unfold R at hd
        split_ifs at hd <;> omega
      refine ⟨fun _ => hs, fun _ hz => hit₁_aux5 _ _ _ hb ?_⟩
      rw [← hs,hz] at hd
      simp only [not_true_eq_false,false_and,ite_false,or_self] at hd
      exact (R_zero.mp hd).2
    · exact ⟨fun he' => (he he').elim,fun he' => (he he').elim⟩
  have heq (hd : R h = Cell.label (m%2) (m%7) s (I w) (J w) ∨ R h = tag₁ m w) :
      (active (m%7) s u ↔ ¬ Allowed true m) ∧
      (h%4/2 = side (m%7) s u ↔ h%4 = shift₁ m) ∧
      Cell.label (m%2) (m%7) s (I w) (J w) = tag₁ m w ∧
      slot (m%2) (m%7) s u (I w) (J w) = index₁ m w := by
    obtain ⟨hs,hu⟩ := hc hd
    rw [not1]
    unfold shift₁ tag₁ index₁
    have hx' : h%4 = m%2 + 2*(h%4/2) := by omega
    by_cases h7 : m%7 = 0
    · rw [← hs h7]
      by_cases h3 : s = 0
      · rw [hu h7 h3]
        exact ⟨Iff.rfl,by omega,rfl,rfl⟩
      · unfold active side slot
        simp only [h7,ne_eq,not_true_eq_false,ite_false,h3,not_false_eq_true,
          ite_true,true_or,false_or,iff_self,true_and,and_true]
        omega
    · unfold active side slot Cell.label
      simp only [if_pos h7]
      refine ⟨iff_of_true (Or.inl h7) (Or.inl h7),?_,trivial,trivial⟩
      omega
  unfold Entry Cell.enc
  rw [add_sub_cancel_left,hx,hl]
  change (active (m%7) s u ∧ h%4/2 = side (m%7) s u ∧
    R h = Cell.label (m%2) (m%7) s (I w) (J w) ∧
    F (w+h) h = slot (m%2) (m%7) s u (I w) (J w)) ↔ _
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    obtain ⟨a,b,c,d⟩ := heq (Or.inl h3)
    exact ⟨a.mp h1,b.mp h2,h3.trans c,h4.trans d⟩
  · rintro ⟨h1,h2,h3,h4⟩
    obtain ⟨a,b,c,d⟩ := heq (Or.inr h3)
    exact ⟨a.mpr h1,b.mpr h2,h3.trans c.symm,h4.trans d.symm⟩

theorem hit₁_read {m w h : ℤ} (hs : Hit₁ m w h) :
    ¬ Allowed true m ∧ h%4 = shift₁ m ∧ R h = tag₁ m w ∧ F (w+h) h = index₁ m w := by
  obtain ⟨hx,ha,hb,hl,he⟩ := hs
  exact (read₁ ha hb (by omega) (by omega)).mp he

theorem F_eq (w h : ℤ) : F (w+h) h = Y ((if R h = 0 then 0 else w) + h) := by
  unfold F
  split <;> simp

theorem hit₁_unique {m w h h' : ℤ} (hs : Hit₁ m w h) (ht : Hit₁ m w h') :
    h%44100 = h'%44100 := by
  obtain ⟨_,hx,hr,hf⟩ := hit₁_read hs
  obtain ⟨_,hx',hr',hf'⟩ := hit₁_read ht
  have hR := hr.trans hr'.symm
  have hr0 := R_eq.mp hR
  apply pack (hx.trans hx'.symm)
  · have ha := hs.2.1
    have hb := ht.2.1
    have e : (m-h)%3 = (m-h')%3 := Int.ModEq.sub_left _ hr0.1
    have eq1 := Int.emod_emod_of_dvd (m-h) (show (3:ℤ) ∣ 9 by decide)
    have eq2 := Int.emod_emod_of_dvd (m-h') (show (3:ℤ) ∣ 9 by decide)
    rw [Int.emod_eq_of_lt (Int.emod_nonneg _ (by decide)) ha] at eq1
    rw [Int.emod_eq_of_lt (Int.emod_nonneg _ (by decide)) hb] at eq2
    have hh : m-h ≡ m-h' [ZMOD 9] := eq1.trans (e.trans eq2.symm)
    simpa using hh.sub_left m
  · have ha := hs.2.2.1
    have hb := ht.2.2.1
    have e : (m-h)%5 = (m-h')%5 := Int.ModEq.sub_left _ hr0.2
    have eq1 := Int.emod_emod_of_dvd (m-h) (show (5:ℤ) ∣ 25 by decide)
    have eq2 := Int.emod_emod_of_dvd (m-h') (show (5:ℤ) ∣ 25 by decide)
    rw [Int.emod_eq_of_lt (Int.emod_nonneg _ (by decide)) ha] at eq1
    rw [Int.emod_eq_of_lt (Int.emod_nonneg _ (by decide)) hb] at eq2
    have hh : m-h ≡ m-h' [ZMOD 25] := eq1.trans (e.trans eq2.symm)
    simpa using hh.sub_left m
  · have hh : h%7 = h'%7 := by
      have e : m-h ≡ m-h' [ZMOD 7] := hs.2.2.2.1.trans ht.2.2.2.1.symm
      simpa using e.sub_left m
    rw [F_eq, hR] at hf
    rw [F_eq] at hf'
    let z := if R h' = 0 then 0 else w
    have hz : z+h ≡ z+h' [ZMOD 49] := by
      change (z+h)%49 = (z+h')%49
      rw [Y_decomp,Y_decomp (z+h'),show Y (z+h)=Y (z+h') from hf.trans hf'.symm,
        show (z+h)%7 = (z+h')%7 from Int.ModEq.add_left _ hh]
    exact Int.ModEq.add_left_cancel (Int.ModEq.refl z) hz

theorem valid₁ (m w : ℤ) (hm : ¬ Allowed true m) :
    (0 ≤ tag₁ m w ∧ tag₁ m w < 15) ∧ (0 ≤ index₁ m w ∧ index₁ m w < 7) := by
  let ip := (I w + I m)%3
  let jp := (J w + J m)%5
  have hi : (ip-I w)%3 = I m := by
    have ha := I_bound m
    unfold ip
    omega
  have hj : (jp-J w)%5 = J m := by
    have ha := J_bound m
    unfold jp
    omega
  have hc : enc ip jp (m%2) (m%7) (I w) (J w) (side (m%7) (I m) (J m))
      (tag₁ m w) (index₁ m w) := by
    unfold enc
    dsimp only
    rw [hi,hj]
    exact ⟨not1.mp hm,rfl,rfl,rfl⟩
  have ht := (decode (by omega) (by omega) (I_bound w) (J_bound w)
    (by unfold ip; omega) (by unfold jp; omega) hc).1
  unfold good at ht
  omega

theorem place_y (m z f h : ℤ) (hf : 0 ≤ f ∧ f < 7)
    (hy : h%49 = ((z+m)%7+7*f-z)%49) :
    (m-h)%7 = 0 ∧ Y (z+h) = f := by
  have ht : z+h ≡ z+((z+m)%7+7*f-z) [ZMOD 49] := Int.ModEq.add_left z hy
  rw [add_sub_cancel] at ht
  have hs := ht.of_dvd (show (7:ℤ) ∣ 49 by decide)
  change (z+h)%49 = ((z+m)%7+7*f)%49 at ht
  change (z+h)%7 = ((z+m)%7+7*f)%7 at hs
  unfold Y
  omega

theorem hit₁_exists (m w : ℤ) (hm : ¬ Allowed true m) : ∃ h, Hit₁ m w h := by
  obtain ⟨hr,hf⟩ := valid₁ m w hm
  let z := if tag₁ m w = 0 then 0 else w
  obtain ⟨h,h4,h9,h25,h49⟩ := crt (shift₁ m) (m-(m-tag₁ m w/5)%3)
    (m-(m-tag₁ m w%5)%5) ((z+m)%7 + 7*index₁ m w-z)
  have hs : h%4 = shift₁ m ∧ h%2 = m%2 := by
    have ht := side_bound (m%7) (I m) (J m)
    unfold shift₁ at *
    omega
  have ha : h%3 = tag₁ m w/5 ∧ (m-h)%9 < 3 := by
    have e : m-h ≡ m-(m-(m-tag₁ m w/5)%3) [ZMOD 9] := Int.ModEq.sub_left m h9
    rw [sub_sub_cancel] at e
    have e' := e.of_dvd (show (3:ℤ) ∣ 9 by decide)
    have e'' : m-h ≡ m-tag₁ m w/5 [ZMOD 3] := e'.trans (Int.mod_modEq _ _)
    have e3 : h ≡ tag₁ m w/5 [ZMOD 3] := by simpa using e''.sub_left m
    change (m-h)%9 = (m-tag₁ m w/5)%3%9 at e
    change h%3 = (tag₁ m w/5)%3 at e3
    clear h4 h9 h25 h49 hs
    omega
  have hb : h%5 = tag₁ m w%5 ∧ (m-h)%25 < 5 := by
    have e : m-h ≡ m-(m-(m-tag₁ m w%5)%5) [ZMOD 25] := Int.ModEq.sub_left m h25
    rw [sub_sub_cancel] at e
    have e' := e.of_dvd (show (5:ℤ) ∣ 25 by decide)
    have e'' : m-h ≡ m-tag₁ m w%5 [ZMOD 5] := e'.trans (Int.mod_modEq _ _)
    have e5 : h ≡ tag₁ m w%5 [ZMOD 5] := by simpa using e''.sub_left m
    change (m-h)%25 = (m-tag₁ m w%5)%5%25 at e
    change h%5 = tag₁ m w%5%5 at e5
    clear h4 h9 h25 h49 hs ha
    omega
  have hR : R h = tag₁ m w := by unfold R; rw [ha.1,hb.1]; omega
  obtain ⟨hl,hy⟩ := place_y m z _ h hf h49
  refine ⟨h,by omega,ha.2,hb.2,hl,(read₁ ha.2 hb.2 hs.2 (by omega)).mpr
    ⟨hm,hs.1,hR,?_⟩⟩
  rw [F_eq,hR]
  exact hy

end PlanarTiling.Table
