import PlanarTiling.TableInterface

/-!
# CRT representatives of the manuscript's two masks

The exceptional column differs from the usual lift by exactly 44100.
The mod-4 digit first determines the paired column. Subtracting that
digit times k and reducing modulo 44100 recovers its base.
-/
namespace PlanarTiling.Table
open CompactMasks

def InMask (t : Bool) (z : ℤ) : Prop :=
  Allowed t z ∧ (if t then z%2 = 0 else z%4 < 2)

private theorem mask_spec (t : Bool) (n : ℕ) : n ∈ indices t ↔
    ∃ b d : ℕ, b < 44100 ∧ 4 ∣ b ∧ Allowed t b ∧
      (d = 0 ∨ d = (if t then 2 else 1)) ∧ column b d = n := by
  cases t
  · change n ∈ S₀ ↔ _
    rw [mem₀]
    simp only [Base₀,Allowed,Bool.false_eq_true,if_false,k]
    refine exists_congr fun b => ?_
    rw [← exists_and_left]
    exact exists_congr fun d => by omega
  change n ∈ S₁ ↔ _
  rw [mem₁]
  simp only [Base₁,Allowed,if_true,k]
  refine exists_congr fun b => ?_
  rw [← exists_and_left]
  exact exists_congr fun d => by omega

private theorem column_residue (b d : ℕ) :
    (column b d : ℤ) ≡ b + (d:ℤ)*11025 [ZMOD 44100] := by
  rw [column]
  split
  · rename_i e
    rw [e.1,e.2]
    decide
  simp [k]

private theorem digit_eq {b d : ℕ} {z : ℤ} (hb : 4 ∣ b) (hd : d ≤ 2)
    (he : (column b d : ℤ) ≡ z [ZMOD 44100]) : z%4 = d := by
  have h := (he.symm.trans (column_residue b d)).of_dvd (by decide : (4:ℤ) ∣ 44100)
  have e : z%4 = ((b:ℤ) + d*11025)%4 := h
  omega

private theorem mask_congr {a b : ℤ} (h : a ≡ b [ZMOD 11025]) (t : Bool) :
    Allowed t a ↔ Allowed t b := by
  have hm (r : ℤ) (hr : r ∣ 11025) : a%r = b%r := h.of_dvd hr
  unfold Allowed
  rw [hm 9 (by decide),hm 25 (by decide),hm 7 (by decide),hm 3 (by decide),
    hm 5 (by decide),hm 49 (by decide)]

theorem mask_mem {t : Bool} {n : ℕ} (hn : n ∈ indices t) : InMask t n := by
  obtain ⟨b,d,_,hb,ha,hd,rfl⟩ := (mask_spec t n).mp hn
  have h₂ : d ≤ 2 := by split at hd <;> omega
  have h₄ := digit_eq hb h₂ (Int.ModEq.refl (column b d : ℤ))
  have h := (column_residue b d).of_dvd (by decide : (11025:ℤ) ∣ 44100)
  have e : (column b d : ℤ) ≡ b [ZMOD 11025] := by
    apply h.trans
    exact Int.add_mul_emod_self_right _ _ _
  refine ⟨(mask_congr e t).mpr ha,?_⟩
  cases t <;> simp only [if_true,Bool.false_eq_true,if_false] at hd ⊢ <;> omega

theorem mask_lift {t : Bool} {z : ℤ} (hz : InMask t z) :
    ∃! n : ℕ, n ∈ indices t ∧ (n:ℤ)%44100 = z%44100 := by
  let d := (z%4).toNat
  have hd : (d:ℤ) = z%4 := by unfold d; omega
  have ht : d = 0 ∨ d = (if t then 2 else 1) := by
    have hh := hz.2
    cases t <;> simp only [if_true,Bool.false_eq_true,if_false] at hh ⊢ <;> omega
  let b := ((z-d*11025)%44100).toNat
  have hb : (b:ℤ) = (z-d*11025)%44100 := by unfold b; omega
  have h₁ : b < 44100 := by omega
  have h₂ : 4 ∣ b := by omega
  have h : (b:ℤ) ≡ z-d*11025 [ZMOD 44100] := by rw [hb]; exact Int.mod_modEq _ _
  have e : (b:ℤ) ≡ z [ZMOD 11025] := by
    apply (h.of_dvd (by decide : (11025:ℤ) ∣ 44100)).trans
    exact Int.sub_mul_emod_self_right _ _ _
  refine ⟨column b d,⟨(mask_spec _ _).mpr ⟨b,d,h₁,h₂,(mask_congr e t).mpr hz.1,ht,rfl⟩,
    ?_⟩,?_⟩
  · exact (column_residue b d).trans (by simpa using h.add_right ((d:ℤ)*11025))
  rintro n ⟨hn,he⟩
  obtain ⟨a,c,ha,h₄,_,hc,rfl⟩ := (mask_spec t n).mp hn
  have h₂' : c ≤ 2 := by split at hc <;> omega
  have ed : c = d := by exact_mod_cast (digit_eq h₄ h₂' (z := z) he).symm.trans hd.symm
  subst c
  have h' : (a:ℤ) + d*11025 ≡ (b:ℤ) + d*11025 [ZMOD 44100] :=
    (column_residue a d).symm.trans ((show (column a d:ℤ) ≡ z [ZMOD 44100] from he).trans
      (by simpa using (h.add_right ((d:ℤ)*11025)).symm))
  have heq : (a:ℤ)%44100 = (b:ℤ)%44100 :=
    Int.ModEq.add_right_cancel (Int.ModEq.refl _) h'
  rw [show a = b by omega]

end PlanarTiling.Table
