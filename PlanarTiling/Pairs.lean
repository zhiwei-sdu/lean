import PlanarTiling.Rows

/-! Section 5, equation (5.1), stated with the sets of incident layers
at a fixed pair of residues. A horizontal displacement c is read only
modulo 4 and J. We derive the matching used in (6.1) from equal counts. -/
noncomputable section
namespace PlanarTiling.Construction
open Reading

abbrev Family := Bool → ℤ → ℤ → Finset ℤ

def Place (B : Family) (t : Bool) (i m c : ℤ) : Prop :=
  A t (m-c) ∧ i ∈ B t (c%4) (c%J)

structure PartialTilings (B : Family) : Prop where
  bounds : ∀ t p r i, i ∈ B t p r → 0 ≤ i ∧ i < 105
  balanced : ∀ p r, (B false p r).card = (B true p r).card
  image : ∀ t i m, 0 ≤ i → i < 105 → (¬ F t m ↔ ∃ c, Place B t i m c)
  unique : ∀ t i m c d, Place B t i m c → Place B t i m d →
    c ≡ d [ZMOD 4] ∧ c ≡ d [ZMOD J]

/-- Lemma 5.1. The free indices p and r can be taken modulo 4 and J
respectively by extending the family periodically to the integers. -/
def Lemma51 : Prop := ∃ B : Family, PartialTilings B

def rel (a : Matching) (t : Bool) (c i j : ℤ) :=
  if t then a (c%4) (c%J) j i else a (c%4) (c%J) i j

structure Paired (B : Family) (a : Matching) : Prop where
  domain : ∀ t c i, i ∈ B t (c%4) (c%J) ↔ ∃ j, rel a t c i j
  valid : ∀ t c i j, rel a t c i j → 0 ≤ j ∧ j < 105
  single : ∀ t c i j k, rel a t c i j → rel a t c i k → j = k

theorem make_pairs {B : Family} (hb : PartialTilings B) :
    ∃ a : Matching, ExcludesZero a ∧ Paired B a := by
  let e : ∀ p r, ↥(B false p r) ≃ ↥(B true p r) := fun p r =>
    Fintype.equivOfCardEq (by simpa using hb.balanced p r)
  let raw : Matching := fun p r i j =>
    ∃ x : ↥(B false p r), x.val = i ∧ (e p r x).val = j
  let a : Matching := fun p => raw (p%4)
  have hit (c i j : ℤ) : a (c%4) (c%J) i j ↔
      ∃ x : ↥(B false (c%4) (c%J)), x.val = i ∧ (e (c%4) (c%J) x).val = j := by
    change raw (c%4%4) (c%J) i j ↔ raw (c%4) (c%J) i j
    rw [Int.emod_emod]
  refine ⟨a,?_,⟨?_,?_,?_⟩⟩
  · rintro p i j ⟨x,rfl,_⟩
    obtain ⟨hl,hu⟩ := hb.bounds _ _ _ _ x.property
    obtain ⟨c,⟨_,_,hp,hk⟩,_⟩ := crt_lift p 0
    have hj := hk.of_dvd (show J ∣ K by decide)
    have h : Place B false x.val c c := by
      refine ⟨by rw [sub_self]; unfold A P F; decide,?_⟩
      rw [show c%4 = p%4 from hp,show c%J = 0%J from hj,Int.zero_emod]
      exact x.property
    exact ((hb.image _ _ _ hl hu).mpr ⟨c,h⟩) ((F_congr false hj).mpr (by unfold F; decide))
  · intro t c i
    cases t
    · simp only [rel,Bool.false_eq_true,if_false,hit]
      constructor
      · intro h
        exact ⟨_,⟨i,h⟩,rfl,rfl⟩
      · rintro ⟨_,x,rfl,_⟩
        exact x.property
    · simp only [rel,if_true,hit]
      constructor
      · intro h
        obtain ⟨x,hx⟩ := (e (c%4) (c%J)).surjective ⟨i,h⟩
        exact ⟨x.val,x,rfl,congrArg Subtype.val hx⟩
      · rintro ⟨_,x,_,rfl⟩
        exact (e (c%4) (c%J) x).property
  · intro t c i j
    cases t <;> simp only [rel,Bool.false_eq_true,if_false,if_true,hit]
    · rintro ⟨x,_,rfl⟩
      exact hb.bounds _ _ _ _ (e (c%4) (c%J) x).property
    · rintro ⟨x,rfl,_⟩
      exact hb.bounds _ _ _ _ x.property
  · intro t c i j k
    cases t <;> simp only [rel,Bool.false_eq_true,if_false,if_true,hit]
    · rintro ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      rw [show x = y from Subtype.ext (hx.trans hy.symm)]
    · rintro ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
      exact congrArg Subtype.val ((e (c%4) (c%J)).injective (Subtype.ext (hx.trans hy.symm)))

end PlanarTiling.Construction
