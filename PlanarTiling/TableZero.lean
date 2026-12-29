import PlanarTiling.TableDigits

/-! Appendix A, Step 4, table 0. Recover the label and the index f
from the output and row. The direction bit then singles out one cell. -/
namespace PlanarTiling.Table
open Cell

def Hit₀ (m w h : ℤ) : Prop :=
  (m-h)%4 < 2 ∧ R h = R m ∧ (m-h)%49 < 7 ∧ Entry h w (w-h)

def digit₀ (m : ℤ) := (m - eps (R m) (Y m))%2
def shift₀ (m : ℤ) := (m-digit₀ m)%4

theorem eps_F (m w : ℤ) : eps (R m) (F w m) = eps (R m) (Y m) := by
  unfold eps F
  split <;> rfl

theorem digit_spec (m : ℤ) (hm : ¬ Allowed false m) :
    shift₀ m % 2 = eps (R m) (Y m) ∧ (m-shift₀ m)%4 < 2 := by
  have hr := R_bound m
  have hy := Y_bound m
  have h := not0.mp hm
  have he : 0 ≤ eps (R m) (Y m) ∧ eps (R m) (Y m) < 2 := by
    unfold eps
    split_ifs <;> omega
  unfold shift₀ digit₀
  omega


theorem zero_l {ip jp e l i j d f : ℤ}
    (he : 0 ≤ e ∧ e < 2) (hl : 0 ≤ l ∧ l < 7) (hi : 0 ≤ i ∧ i < 3)
    (hj : 0 ≤ j ∧ j < 5) (h : enc ip jp e l i j d 0 f) : l = 0 := by
  have hr := h.2.2.1
  unfold Cell.label mag at hr
  split_ifs at hr <;> omega

theorem low₀ {m w h : ℤ} (hr : R h = R m) (hy : (m-h)%49 < 7)
    (hl : R m = 0 → h%7 = 0) : F w h = F w m := by
  unfold F
  rw [hr]
  split
  · have hh := hl ‹R m = 0›
    have hx := Y_decomp h
    have hm := Y_decomp m
    have hw := Y_bound m
    have hv := Y_bound h
    omega
  · rfl

theorem hit₀_read {m w h : ℤ} (hs : Hit₀ m w h) :
    ¬ Allowed false m ∧ (m-h)%4 = digit₀ m ∧ h%4 = shift₀ m ∧
    h%7 = readL (shift₀ m%2) (shift₀ m/2) (R m) (F w m) ∧
    I (w-h) = readI (I w) (shift₀ m%2) (shift₀ m/2) (R m) (F w m) ∧
    J (w-h) = readJ (J w) (shift₀ m%2) (shift₀ m/2) (R m) (F w m) := by
  obtain ⟨ha,hr,hy,he⟩ := hs
  unfold Entry at he
  rw [sub_sub_cancel,hr] at he
  have hl : R m = 0 → h%7 = 0 := by
    intro h0
    rw [h0] at he
    exact zero_l (by omega) (by omega) (I_bound _) (J_bound _) he
  rw [low₀ hr hy hl] at he
  obtain ⟨hg,hl',hi,hj⟩ := decode (by omega) (by omega) (I_bound _) (J_bound _)
    (I_bound _) (J_bound _) he
  obtain ⟨hp,hq⟩ := (good_iff (by omega) (R_bound _) (F_bound _ _)).mp hg
  rw [eps_F] at hq
  have hd : (m-h)%4 = digit₀ m := by unfold digit₀; omega
  have hx : h%4 = shift₀ m := by unfold shift₀; omega
  have hm : ¬ Allowed false m := by
    rw [not0]
    unfold F at hp
    split at hp <;> omega
  refine ⟨hm,hd,hx,?_⟩
  rw [← hx,Int.emod_emod_of_dvd _ (show (2:ℤ) ∣ 4 by decide)]
  exact ⟨hl',hi,hj⟩

theorem sub_cancel {x y w n : ℤ} (e : (w-x)%n = (w-y)%n) : x%n = y%n := by
  have h : w-x ≡ w-y [ZMOD n] := e
  simpa using h.sub_left w

theorem hit₀_unique {m w h h' : ℤ} (hs : Hit₀ m w h) (ht : Hit₀ m w h') :
    h%44100 = h'%44100 := by
  obtain ⟨_,_,hx,hl,hi,hj⟩ := hit₀_read hs
  obtain ⟨_,_,hx',hl',hi',hj'⟩ := hit₀_read ht
  have hr := R_eq.mp (hs.2.1.trans ht.2.1.symm)
  apply pack (hx.trans hx'.symm)
  · apply sub_cancel (w:=w)
    rw [I_decomp,I_decomp (w-h'),hi,hi',show (w-h)%3 = (w-h')%3 from Int.ModEq.sub_left _ hr.1]
  · apply sub_cancel (w:=w)
    rw [J_decomp,J_decomp (w-h'),hj,hj',show (w-h)%5 = (w-h')%5 from Int.ModEq.sub_left _ hr.2]
  · apply sub_cancel (w:=m)
    have e : (m-h)%7 = (m-h')%7 := Int.ModEq.sub_left _ (hl.trans hl'.symm)
    have e1 := Int.emod_emod_of_dvd (m-h) (show (7:ℤ) ∣ 49 by decide)
    have e2 := Int.emod_emod_of_dvd (m-h') (show (7:ℤ) ∣ 49 by decide)
    rw [Int.emod_eq_of_lt (Int.emod_nonneg _ (show (49:ℤ) ≠ 0 by decide)) hs.2.2.1] at e1
    rw [Int.emod_eq_of_lt (Int.emod_nonneg _ (show (49:ℤ) ≠ 0 by decide)) ht.2.2.1] at e2
    exact e1.trans (e.trans e2.symm)

theorem take3 (w m i h : ℤ) (hi : 0 ≤ i ∧ i < 3)
    (hx : h%9 = (w-(3*i+(w-m)%3))%9) : h%3 = m%3 ∧ I (w-h) = i := by
  have he : w-h ≡ w-(w-(3*i+(w-m)%3)) [ZMOD 9] := Int.ModEq.sub_left w hx
  rw [sub_sub_cancel] at he
  have hh := he.of_dvd (show (3:ℤ) ∣ 9 by decide)
  change (w-h)%9 = (3*i+(w-m)%3)%9 at he
  change (w-h)%3 = (3*i+(w-m)%3)%3 at hh
  unfold I
  omega

theorem take5 (w m j h : ℤ) (hj : 0 ≤ j ∧ j < 5)
    (hx : h%25 = (w-(5*j+(w-m)%5))%25) : h%5 = m%5 ∧ J (w-h) = j := by
  have he : w-h ≡ w-(w-(5*j+(w-m)%5)) [ZMOD 25] := Int.ModEq.sub_left w hx
  rw [sub_sub_cancel] at he
  have hh := he.of_dvd (show (5:ℤ) ∣ 25 by decide)
  change (w-h)%25 = (5*j+(w-m)%5)%25 at he
  change (w-h)%5 = (5*j+(w-m)%5)%5 at hh
  unfold J
  omega

theorem take7 (m l h : ℤ) (hl : 0 ≤ l ∧ l < 7)
    (hx : h%49 = (m-(m-l)%7)%49) : h%7 = l ∧ (m-h)%49 < 7 := by
  have he : m-h ≡ m-(m-(m-l)%7) [ZMOD 49] := Int.ModEq.sub_left m hx
  rw [sub_sub_cancel] at he
  have hh := he.of_dvd (show (7:ℤ) ∣ 49 by decide)
  change (m-h)%49 = (m-l)%7%49 at he
  change (m-h)%7 = (m-l)%7%7 at hh
  omega

theorem hit₀_exists (m w : ℤ) (hm : ¬ Allowed false m) : ∃ h, Hit₀ m w h := by
  obtain ⟨he,hs⟩ := digit_spec m hm
  have ho : R m ≠ 0 ∨ F w m ≠ 0 := by
    have ha := not0.mp hm
    unfold F
    split <;> omega
  have hg : good (shift₀ m%2) (R m) (F w m) :=
    (good_iff (by omega) (R_bound _) (F_bound _ _)).mpr ⟨ho,by rw [eps_F,he]⟩
  have hd : 0 ≤ shift₀ m/2 ∧ shift₀ m/2 < 2 := by unfold shift₀; omega
  obtain ⟨l,i,j,hl,hi,hj,hc⟩ := encode (by omega) hd (I_bound w) (J_bound w) hg
  obtain ⟨h,h4,h9,h25,h49⟩ := crt (shift₀ m) (w-(3*i+(w-m)%3))
    (w-(5*j+(w-m)%5)) (m-(m-l)%7)
  obtain ⟨ha,hia⟩ := take3 w m i h hi h9
  obtain ⟨hb,hjb⟩ := take5 w m j h hj h25
  obtain ⟨hl',hy⟩ := take7 m l h hl h49
  have hr := R_eq.mpr ⟨ha,hb⟩
  have hz : R m = 0 → h%7 = 0 := by
    intro h0
    rw [h0] at hc
    exact hl'.trans (zero_l (by omega) hl hi hj hc)
  have h4' : (m-h)%4 = (m-shift₀ m)%4 := Int.ModEq.sub_left _ h4
  refine ⟨h,h4' ▸ hs,hr,hy,?_⟩
  unfold Entry
  have hx : h%2 = shift₀ m%2 := Int.ModEq.of_dvd (show (2:ℤ) ∣ 4 by decide) h4
  rw [sub_sub_cancel,hr,hl',hia,hjb,hx,h4,Int.emod_eq_of_lt
    (show 0 ≤ shift₀ m by unfold shift₀; omega) (show shift₀ m < 4 by unfold shift₀; omega),
    low₀ hr hy hz]
  exact hc

end PlanarTiling.Table
