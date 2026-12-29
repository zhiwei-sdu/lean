import PlanarTiling.TableZero
import PlanarTiling.TableOne
import PlanarTiling.TableColumns

/-! Lemma 2.1 in integer coordinates. Convert the unique horizontal
residue in each row to the unique actual column of the finite mask. -/
namespace PlanarTiling.Table

def Hit (t : Bool) (m w h : ℤ) : Prop :=
  InMask t (m-h) ∧ Entry h (if t then w+h else w) (if t then w else w-h)

theorem hit_false {m w h : ℤ} : Hit false m w h ↔ Hit₀ m w h := by
  simp only [Hit,InMask,Allowed,Hit₀,Bool.false_eq_true,ite_false,R_eq,
    Int.emod_eq_emod_iff_emod_sub_eq_zero]
  have ha : (m-h)%3 = 0 ↔ (h-m)%3 = 0 := by omega
  have hb : (m-h)%5 = 0 ↔ (h-m)%5 = 0 := by omega
  rw [ha,hb]
  tauto

theorem hit_true {m w h : ℤ} : Hit true m w h ↔ Hit₁ m w h := by
  simp only [Hit,InMask,Allowed,Hit₁,ite_true]
  tauto

theorem hit_of_select {t : Bool} {m w : ℤ} {n : ℕ} (hn : Select Entry t m w n) :
    Hit t m w (m-n) := by
  refine ⟨?_,hn.2⟩
  rw [sub_sub_cancel]
  exact mask_mem hn.1

theorem hit_exists (t : Bool) (m w : ℤ) (hm : ¬ Allowed t m) : ∃ h, Hit t m w h := by
  cases t
  · exact (hit₀_exists m w hm).imp fun _ hh => hit_false.mpr hh
  · exact (hit₁_exists m w hm).imp fun _ hh => hit_true.mpr hh

theorem hit_same {t : Bool} {m w w' h h' : ℤ} (hh : Hit t m w h) (hh' : Hit t m w' h') :
    h%4 = h'%4 := by
  cases t
  · exact (hit₀_read (hit_false.mp hh)).2.2.1.trans (hit₀_read (hit_false.mp hh')).2.2.1.symm
  · exact (hit₁_read (hit_true.mp hh)).2.1.trans (hit₁_read (hit_true.mp hh')).2.1.symm

theorem hit_unique {t : Bool} {m w h h' : ℤ} (hh : Hit t m w h) (hh' : Hit t m w h') :
    h%44100 = h'%44100 := by
  cases t
  · exact hit₀_unique (hit_false.mp hh) (hit_false.mp hh')
  · exact hit₁_unique (hit_true.mp hh) (hit_true.mp hh')

theorem select_off {t : Bool} {m w : ℤ} {n : ℕ} (hn : Select Entry t m w n) :
    ¬ Allowed t m := by
  cases t
  · exact (hit₀_read (hit_false.mp (hit_of_select hn))).1
  · exact (hit₁_read (hit_true.mp (hit_of_select hn))).1

theorem select_same {t : Bool} {m w w' : ℤ} {n n' : ℕ}
    (hn : Select Entry t m w n) (hn' : Select Entry t m w' n') : n%4 = n'%4 := by
  have e := sub_cancel (hit_same (hit_of_select hn) (hit_of_select hn'))
  omega

theorem select_unique (t : Bool) (m w : ℤ) (hm : ¬ Allowed t m) :
    ∃! n, Select Entry t m w n := by
  obtain ⟨h,hh⟩ := hit_exists t m w hm
  obtain ⟨n,⟨hn,hr⟩,hu⟩ := mask_lift hh.1
  have he : m-(n:ℤ) ≡ h [ZMOD 44100] := by
    have h0 : (n:ℤ) ≡ m-h [ZMOD 44100] := hr
    simpa using h0.sub_left m
  have h4 := he.of_dvd (show (4:ℤ) ∣ 44100 by decide)
  have hk := he.of_dvd (show (11025:ℤ) ∣ 44100 by decide)
  refine ⟨n,⟨hn,?_⟩,?_⟩
  · apply (entry_congr h4 _ _).mpr hh.2
    · split
      · exact hk.add_left w
      · rfl
    · split
      · rfl
      · exact hk.sub_left w
  · intro n' hn'
    apply hu
    refine ⟨hn'.1,?_⟩
    have hm' : m-(n':ℤ) ≡ h [ZMOD 44100] := hit_unique (hit_of_select hn') hh
    simpa using hm'.sub_left m

/-- Lemma 2.1, including existence, exclusion, uniqueness and the
independence of the first coordinate from the choice of row. -/
theorem lemma21 : Good Entry :=
  ⟨select_unique,select_off,select_same,entry_congr⟩

end PlanarTiling.Table
