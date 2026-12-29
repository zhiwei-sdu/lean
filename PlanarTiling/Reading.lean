import PlanarTiling.Masks
import Mathlib.Data.Int.ModEq

/-! Lemma 6.1: within a matching fiber every allowed layer has exactly
one horizontal lift modulo N. All remainders are Euclidean, including
for negative q and h. Integers represent residue classes. -/

namespace PlanarTiling.Reading

open Masks

abbrev K : ℤ := 1157625
abbrev J : ℤ := 11025
abbrev L : ℤ := 4630500

theorem constants : K = (k:ℤ) ∧ J = (R:ℤ) ∧ L = (N:ℤ) := by decide

def layer (v : ℤ) := (v % K) / J
def orient (t : Bool) (h : ℤ) := if t then -h else h

theorem layer_range (v : ℤ) : 0 ≤ layer v ∧ layer v < 105 := by
  unfold layer K J; omega

theorem crt_lift (c z : ℤ) :
    ∃! h : ℤ, 0 ≤ h ∧ h < L ∧ h ≡ c [ZMOD 4] ∧ h ≡ z [ZMOD K] := by
  let h := (z + (c-z)*K) % L
  have e : h ≡ z + (c-z)*K [ZMOD L] := Int.mod_modEq _ _
  have ep : h ≡ c [ZMOD 4] := by
    have h1 : K ≡ 1 [ZMOD 4] := by decide
    have h2 := (e.of_dvd (show (4:ℤ) ∣ L by decide)).trans
      ((h1.mul_left (c-z)).add_left z)
    simpa using h2
  have ek : h ≡ z [ZMOD K] := by
    have h1 : K ≡ 0 [ZMOD K] := by decide
    have h2 := (e.of_dvd (show K ∣ L by decide)).trans ((h1.mul_left (c-z)).add_left z)
    simpa using h2
  have h0 : 0 ≤ h := Int.emod_nonneg _ (by decide : L ≠ 0)
  have hL : h < L := Int.emod_lt_of_pos _ (by decide : 0 < L)
  refine ⟨h, ⟨h0,hL,ep,ek⟩, ?_⟩
  rintro y ⟨hy,hy',ey,ey'⟩
  have eq : y ≡ h [ZMOD L] :=
    (Int.modEq_and_modEq_iff_modEq_mul (m := 4) (n := K) (by decide)).mp
      ⟨ey.trans ep.symm, ey'.trans ek.symm⟩
  exact (Int.emod_eq_of_lt hy hy').symm.trans
    (Eq.trans eq (Int.emod_eq_of_lt h0 hL))

theorem oriented {a b : ℤ} (t : Bool) (h : a ≡ b [ZMOD J]) :
    orient t a ≡ orient t b [ZMOD J] := by
  cases t
  · exact h
  · exact h.neg

/-- Of the two layers fix the one read in template t. The function m is
the matched layer in the other template, on its domain of definition.
For t=true it is the inverse matching. -/
def Lift (t : Bool) (v c j h : ℤ) : Prop :=
  0 ≤ h ∧ h < L ∧ h ≡ c [ZMOD 4] ∧ h ≡ c [ZMOD J] ∧
    layer (v - orient t h) = j

theorem read_layer (t : Bool) (v c j : ℤ) (hj : 0 ≤ j) (hj' : j < 105) :
    ∃! h, Lift t v c j h := by
  let w := (v - orient t c) % J + J*j
  have wr : 0 ≤ w ∧ w < K ∧ w / J = j := by
    unfold w J K; omega
  have we : w ≡ v - orient t c [ZMOD J] := by
    unfold Int.ModEq w
    rw [Int.add_mul_emod_self_left, Int.emod_emod]
  let z := orient t (v-w)
  have zc : z ≡ c [ZMOD J] := by
    have hh := oriented t (we.sub_left v)
    cases t <;> simpa [z,orient] using hh
  obtain ⟨h, ⟨h0,hL,hp,hz⟩, hu⟩ := crt_lift c z
  have hc := (hz.of_dvd (show J ∣ K by decide)).trans zc
  have hw : v - orient t h ≡ w [ZMOD K] := by
    cases t
    · simpa [z,orient] using hz.sub_left v
    · simpa [z,orient] using hz.neg.sub_left v
  refine ⟨h, ⟨h0,hL,hp,hc,?_⟩, ?_⟩
  · unfold layer
    rw [show (v-orient t h)%K = w%K from hw, Int.emod_eq_of_lt wr.1 wr.2.1]
    exact wr.2.2
  · rintro a ⟨a0,aL,ap,ac,aj⟩
    apply hu
    refine ⟨a0,aL,ap,?_⟩
    have hmod : (v - orient t a) % K % J = (v - orient t c) % J := by
      rw [Int.emod_emod_of_dvd _ (show J ∣ K by decide)]
      exact (oriented t ac).sub_left _
    have hval : (v - orient t a) % K = w := by
      have he := Int.emod_add_mul_ediv ((v-orient t a)%K) J
      unfold layer at aj
      rw [hmod, aj] at he
      exact he.symm
    have ha : v - orient t a ≡ w [ZMOD K] :=
      hval.trans (Int.emod_eq_of_lt wr.1 wr.2.1).symm
    cases t
    · simpa [z,orient] using ha.sub_left v
    · simpa [z,orient] using (ha.sub_left v).neg

/-- The fiber statement for an arbitrary perfect matching relation.
The relation is already oriented from the fixed layer to its partner. -/
theorem read_match (t : Bool) (v c : ℤ) (rel : ℤ → ℤ → Prop)
    (allowed : Prop) (matching : allowed ↔ ∃ j, rel (layer v) j)
    (valid : ∀ j, rel (layer v) j → 0 ≤ j ∧ j < 105)
    (unique : ∀ j j', rel (layer v) j → rel (layer v) j' → j = j') :
    allowed ↔ ∃! h : ℤ, 0 ≤ h ∧ h < L ∧ h ≡ c [ZMOD 4] ∧ h ≡ c [ZMOD J] ∧
      rel (layer v) (layer (v - orient t h)) := by
  constructor
  · intro ok
    obtain ⟨j,hj⟩ := matching.mp ok
    obtain ⟨h,⟨h0,hl,hp,hc,he⟩,hu⟩ := read_layer t v c j (valid _ hj).1 (valid _ hj).2
    refine ⟨h, ⟨h0,hl,hp,hc,by rwa [he]⟩, ?_⟩
    rintro a ⟨ha,hb,hp',hc',he'⟩
    exact hu a ⟨ha,hb,hp',hc',unique _ _ he' hj⟩
  · rintro ⟨_,⟨_,_,_,_,he⟩,_⟩
    exact matching.mpr ⟨_,he⟩

theorem two_readings (q h : ℤ) :
    layer (q - orient false h) = layer (q-h) ∧
    layer ((q-h) - orient true h) = layer q := by
  simp [orient]

end PlanarTiling.Reading
