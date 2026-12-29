import PlanarTiling.Matched

/-! Literal bijection of Lemma 6.1. Residue classes are represented
by their unique integer representatives in half-open intervals. -/
namespace PlanarTiling.Construction
open Reading Set

def residues (h : ℤ) := (h%4,h%J)

def possible (a : Matching) (t : Bool) (v : ℤ) : Set ℤ :=
  {h | 0 ≤ h ∧ h < L ∧ ∃ q : ℤ, input t h q ≡ v [ZMOD K] ∧ Active a true h q}

def matchedLayer (B : Family) (t : Bool) (v : ℤ) : Set (ℤ × ℤ) :=
  {c | 0 ≤ c.1 ∧ c.1 < 4 ∧ 0 ≤ c.2 ∧ c.2 < J ∧ layer v ∈ B t c.1 c.2}

theorem second_read (a : Matching) (t : Bool) (v h : ℤ) :
    (∃ q : ℤ, input t h q ≡ v [ZMOD K] ∧ Active a true h q) ↔
      rel a t h (layer v) (partner t v h) := by
  cases t
  · simp only [input,Active,rel,partner,orient,if_true,Bool.false_eq_true,if_false]
    constructor
    · rintro ⟨q,he,hq⟩
      rwa [← layer_eq he,← layer_eq (he.sub_right h)]
    exact fun hh => ⟨v,Int.ModEq.refl _,hh⟩
  simp only [input,Active,rel,partner,orient,if_true,sub_neg_eq_add]
  constructor
  · rintro ⟨q,he,hq⟩
    rw [← layer_eq he,← layer_eq (he.add_right h),sub_add_cancel]
    exact hq
  exact fun hh => ⟨v+h,by rw [add_sub_cancel_right],
    by rwa [add_sub_cancel_right]⟩

theorem possible_fiber (a : Matching) (t : Bool) (v c h : ℤ) :
    (h ∈ possible a t v ∧ residues h = residues c) ↔
    0 ≤ h ∧ h < L ∧ h ≡ c [ZMOD 4] ∧ h ≡ c [ZMOD J] ∧
      rel a t c (layer v) (partner t v h) := by
  simp only [possible,mem_setOf_eq,second_read,residues,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h₀,hL,hr⟩,h₁,h₂⟩
    exact ⟨h₀,hL,h₁,h₂,(rel_eq a t _ _ h₁ h₂).mp hr⟩
  rintro ⟨h₀,hL,h₁,h₂,hr⟩
  exact ⟨⟨h₀,hL,(rel_eq a t _ _ h₁ h₂).mpr hr⟩,h₁,h₂⟩

variable {B : Family} {a : Matching}

theorem possible_unique (pa : Paired B a) (t : Bool) (v c : ℤ)
    (hc : layer v ∈ B t (c%4) (c%J)) :
    ∃! h, h ∈ possible a t v ∧ residues h = residues c := by
  simp_rw [possible_fiber]
  exact (read_match t v c (rel a t c) _ (pa.domain t c _) (pa.valid t c _) (pa.single t c _)).mp hc

theorem lemma61 (pa : Paired B a) (t : Bool) (v : ℤ) :
    Set.BijOn residues (possible a t v) (matchedLayer B t v) := by
  have hm : MapsTo residues (possible a t v) (matchedLayer B t v) := by
    intro h hh
    have he := (second_read a t v h).mp hh.2.2
    exact ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide),
      Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide),
      (pa.domain t h _).mpr ⟨_,he⟩⟩
  refine ⟨hm,?_,?_⟩
  · intro h hh k hk he
    exact (possible_unique pa t v h (hm hh).2.2.2.2).unique ⟨hh,rfl⟩ ⟨hk,he.symm⟩
  rintro ⟨p,r⟩ ⟨h₀,h₁,h₂,h₃,hb⟩
  obtain ⟨c,⟨_,_,hp,hr⟩,_⟩ := crt_lift p r
  have hP : c%4 = p := Eq.trans hp (Int.emod_eq_of_lt h₀ h₁)
  have hR : c%J = r := Eq.trans (hr.of_dvd (show J ∣ K by decide)) (Int.emod_eq_of_lt h₂ h₃)
  obtain ⟨h,⟨hh,he⟩,_⟩ := possible_unique pa t v c (by rw [hP,hR]; exact hb)
  exact ⟨h,hh,he.trans (Prod.ext hP hR)⟩

end PlanarTiling.Construction
