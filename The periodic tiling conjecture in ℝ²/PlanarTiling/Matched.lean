import PlanarTiling.Pairs

/-! Section 6. From the finite partial tilings (5.1) to a complement of
the real tile, including the template whose last representative is N. -/
namespace PlanarTiling.Construction
open Reading Masks

def input (t : Bool) (m z : ℤ) := if t then z-m else z
def partner (t : Bool) (v h : ℤ) := layer (v - orient t h)

theorem layer_eq {x y : ℤ} (h : x ≡ y [ZMOD K]) : layer x = layer y :=
  congrArg (fun u : ℤ => u / J) h

theorem partner_eq (t : Bool) (v : ℤ) {x y : ℤ} (e : x ≡ y [ZMOD L]) :
    partner t v x = partner t v y := by
  have hk := e.of_dvd (show K ∣ L by decide)
  apply layer_eq
  cases t
  · exact hk.sub_left _
  · exact hk.neg.sub_left _

theorem rel_eq (a : Matching) (t : Bool) {c d : ℤ} (i j : ℤ)
    (h : c ≡ d [ZMOD 4]) (g : c ≡ d [ZMOD J]) :
    rel a t c i j ↔ rel a t d i j := by
  unfold rel
  rw [show c%4 = d%4 from h,show c%J = d%J from g]

theorem second_iff (a : Matching) (t : Bool) (m p z : ℤ) (n : ℕ) :
    ChoiceAt a t m p z true n ↔
      n ∈ cols t ∧ rel a t (m-n) (layer (input t m z)) (partner t (input t m z) (m-n)) := by
  cases t
  · simp [ChoiceAt,optionOK,smallDigit,rel,input,partner,orient]
  · have hn : ((n%k:ℕ):ℤ) ≡ (n:ℤ) [ZMOD K] := by
      rw [Int.natCast_emod]; exact Int.mod_modEq _ _
    have h := hn.sub_left z
    have he : z-(n:ℤ)-(m-n) = z-m := by ring
    have he' : z-m- -(m-(n:ℤ)) = z-n := by ring
    simp only [ChoiceAt,optionOK,smallDigit,if_true,rel,input,partner,orient,
      layer_eq h,layer_eq (h.sub_right (m-(n:ℤ))),he,he']

variable {B : Family} {a : Matching}

theorem second_place (pa : Paired B a) {t : Bool} {m p z : ℤ} {n : ℕ}
    (h : ChoiceAt a t m p z true n) :
    Place B t (layer (input t m z)) m (m-n) := by
  obtain ⟨hn,hh⟩ := (second_iff _ _ _ _ _ _).mp h
  refine ⟨?_, (pa.domain _ _ _).mpr ⟨_,hh⟩⟩
  rw [sub_sub_cancel]
  exact ((col_iff _ _).mp hn).2

theorem second_only (hb : PartialTilings B) (pa : Paired B a) {t : Bool} {m p z : ℤ}
    {n : ℕ} (h : ChoiceAt a t m p z true n) : ¬ F t m :=
  (hb.image t _ m (layer_range _).1 (layer_range _).2).mpr ⟨_,second_place pa h⟩

theorem second_exists (hb : PartialTilings B) (pa : Paired B a) (t : Bool) (m p z : ℤ)
    (hf : ¬ F t m) : ∃! n, ChoiceAt a t m p z true n := by
  let v := input t m z
  obtain ⟨c,hc⟩ := (hb.image t (layer v) m (layer_range _).1 (layer_range _).2).mp hf
  obtain ⟨h,⟨_,_,h4,hJ,hr⟩,hu⟩ :=
    (read_match t v c (rel a t c) _ (pa.domain t c _) (pa.valid t c _) (pa.single t c _)).mp hc.2
  have hA := (A_congr t (h4.sub_left m) (hJ.sub_left m)).mpr hc.1
  obtain ⟨n,hn,he⟩ := get_column hA
  have eh : m - (n:ℤ) ≡ h [ZMOD L] := by
    simpa only [sub_sub_cancel] using he.sub_left m
  have hc4 := (eh.of_dvd (show (4:ℤ) ∣ L by decide)).trans h4
  have hcJ := (eh.of_dvd (show J ∣ L by decide)).trans hJ
  refine ⟨n,(second_iff _ _ _ _ _ _).mpr ⟨hn,?_⟩,?_⟩
  · rw [partner_eq t v eh,rel_eq a t _ _ hc4 hcJ]
    exact hr
  · intro n' he'
    have hc' := second_place pa he'
    obtain ⟨g4,gJ⟩ := hb.unique _ _ _ _ _ hc' hc
    obtain ⟨hn',hr'⟩ := (second_iff _ _ _ _ _ _).mp he'
    let g := m-(n':ℤ)
    have eg : g%L ≡ g [ZMOD L] := Int.mod_modEq _ _
    have eq : g%L = h := by
      apply hu
      refine ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide),
        (eg.of_dvd (by decide)).trans g4,(eg.of_dvd (by decide)).trans gJ,?_⟩
      change rel a t c (layer v) (partner t v (g%L))
      rw [partner_eq t v eg,← rel_eq a t _ _ g4 gJ]
      exact hr'
    have e : g ≡ h [ZMOD L] := eq ▸ eg.symm
    apply column_unique hn' hn
    have e' : m-(n':ℤ) ≡ m-(n:ℤ) [ZMOD L] := e.trans eh.symm
    simpa only [sub_sub_cancel] using e'.sub_left m

theorem horizontal_of_pairs (hb : PartialTilings B) (pa : Paired B a) : Horizontal a := by
  intro t m p z
  by_cases hf : F t m
  · obtain ⟨n,hn,hu⟩ := first_exists a t m p z hf
    refine ⟨(false,n),hn,?_⟩
    rintro ⟨b,r⟩ h
    change ChoiceAt a t m p z b r at h
    cases b
    · exact congrArg (Prod.mk false) (hu r h)
    · exact False.elim (second_only hb pa h hf)
  · obtain ⟨n,hn,hu⟩ := second_exists hb pa t m p z hf
    refine ⟨(true,n),hn,?_⟩
    rintro ⟨b,r⟩ h
    change ChoiceAt a t m p z b r at h
    cases b
    · exact False.elim (hf (first_only h))
    · exact congrArg (Prod.mk true) (hu r h)

theorem covers_of_lemma51 (hf : Lemma51) :
    ∃ a : Matching, ExcludesZero a ∧ Covers starTile (centers a) := by
  obtain ⟨B,hb⟩ := hf
  obtain ⟨a,he,pa⟩ := make_pairs hb
  exact ⟨a,he,covers_of_horizontal (horizontal_of_pairs hb pa)⟩

end PlanarTiling.Construction
