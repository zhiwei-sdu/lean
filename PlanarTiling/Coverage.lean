import PlanarTiling.Vertical
import PlanarTiling.Centers

/-! Reduction of existence in Theorem B to a horizontal matching problem.
All heights and all real horizontal offsets, including cut endpoints, are covered. -/

noncomputable section
open Set
namespace PlanarTiling.Construction
open Masks Reading

def optionOK (a : Matching) (t : Bool) (m p z : ℤ) (b : Bool) (n : ℕ) : Prop :=
  let h := m - (n:ℤ)
  if b then
    let q := z - (smallDigit t n:ℤ)
    a (h%4) (h%J) (layer q) (layer (q-h))
  else h%K = 0 ∧ p ≡ (parityDigit n:ℤ) [ZMOD 2]

def Horizontal (a : Matching) : Prop :=
  ∀ (t : Bool) (m p z : ℤ), ∃! pair : Bool × ℕ,
    pair.2 ∈ cols t ∧ optionOK a t m p z pair.1 pair.2

def baseY (t b : Bool) (y : ℝ) (h : ℤ) := y - Slope b*h - height t

theorem section_active (a : Matching) (t b : Bool) (m q : ℤ) (y : ℝ)
    (n : ℕ) (hn : n ∈ cols t)
    (hs : baseY t b y (m-n) - (q:ℝ)/D ∈ sectionSet t n) :
    Active a b (m-n) q ↔
      optionOK a t m ⌊(D:ℝ)*y⌋ ⌊(D:ℝ)*(y-beta*m)⌋ b n := by
  obtain ⟨_,hq,hq'⟩ := (section_q t n (col_le hn) _ _).mp hs
  cases b
  · have hu : baseY t false y (m-n) = y-height t := by simp [baseY,Slope]
    rw [hu] at hq
    have h := hq.trans ((height_residue y t (show (2:ℤ) ∣ (D:ℤ) by decide)).sub_right _)
    simp only [Active,optionOK,Bool.false_eq_true,if_false]
    refine and_congr_right fun _ => ?_
    have eq : q % 2 = (⌊(D:ℝ)*y⌋ - (parityDigit n:ℤ)) % 2 := h
    unfold Int.ModEq
    omega
  · have hu : baseY t true y (m-n) - beta*n = y-beta*m-height t := by
      simp [baseY,Slope]; ring
    rw [hu] at hq'
    have h := hq'.trans ((height_residue (y-beta*m) t (show (k:ℤ) ∣ (D:ℤ) by decide)).sub_right _)
    simp only [Active,optionOK,if_true,layer]
    apply Iff.of_eq
    exact congrArg₂ (a ((m-(n:ℤ))%4) ((m-(n:ℤ))%J))
      (congrArg (fun u : ℤ => u / J) h)
      (congrArg (fun u : ℤ => u / J) (h.sub_right (m-(n:ℤ))))

theorem horiz_coords (x : ℝ) :
    ∃! v : Bool × ℤ, x - (v.2:ℝ) ∈ cut v.1 := by
  have ha := alpha_range
  let b := decide (alpha ≤ x - (⌊x⌋:ℝ))
  have hb : x - (⌊x⌋:ℝ) ∈ cut b := by
    dsimp [cut,b]
    split
    · rename_i h
      have hh := of_decide_eq_true h
      exact ⟨hh,Int.fract_lt_one x⟩
    · rename_i h
      exact ⟨Int.fract_nonneg x,lt_of_not_ge fun e => h (decide_eq_true e)⟩
  refine ⟨(b,⌊x⌋),hb,?_⟩
  rintro ⟨c,m⟩ h
  change x - (m:ℝ) ∈ cut c at h
  have e : ⌊x⌋ = m := by
    apply Int.floor_eq_iff.mpr
    cases c <;> simp [cut] at h <;> constructor <;> linarith
  subst m
  have eq : c = b := by
    cases c <;> cases e' : b <;> first | rfl | (rw [e'] at hb; simp [cut] at h hb; linarith)
  rw [eq]

theorem hit (x : Plane) (h q : ℤ) (b t : Bool) (n : ℕ) :
    ((x-center b h q).1 - n ∈ cut t ∧ (x-center b h q).2 - height t ∈ sectionSet t n) ↔
    (x.1 - ((h + n : ℤ):ℝ) ∈ cut t ∧ baseY t b x.2 h - (q:ℝ)/D ∈ sectionSet t n) := by
  simp only [center,Prod.fst_sub,Prod.snd_sub,Int.cast_add,Int.cast_natCast,baseY]
  rw [sub_add_eq_sub_sub,sub_add_eq_sub_sub,sub_right_comm _ ((q:ℝ)/D) (height t)]

theorem covers_of_horizontal {a : Matching} (ha : Horizontal a) :
    Covers starTile (centers a) := by
  constructor
  · rw [← decode_range]
    exact countable_range _
  · apply Filter.Eventually.of_forall
    intro x
    obtain ⟨⟨t,m⟩,hu,hunique⟩ := horiz_coords x.1
    obtain ⟨⟨b,n⟩,⟨hn,hopt⟩,hop⟩ :=
      ha t m ⌊(D:ℝ)*x.2⌋ ⌊(D:ℝ)*(x.2-beta*m)⌋
    obtain ⟨q,hq,hqu⟩ := unique_vertical t n (col_le hn) (baseY t b x.2 (m-n))
    refine ⟨center b (m-n) q, ⟨⟨_,_,_,(section_active a t b m q _ n hn hq).mpr hopt,rfl⟩,
      ⟨t,n,hn,(hit x (m-n) q b t n).mpr ⟨?_,hq⟩⟩⟩,?_⟩
    · rw [sub_add_cancel]
      exact hu
    · rintro _ ⟨⟨b',h,q',hc,rfl⟩,⟨t',n',hn',hx,hy⟩⟩
      obtain ⟨ha',hb'⟩ := (hit x h q' b' t' n').mp ⟨hx,hy⟩
      have he := hunique (t',h+n') ha'
      obtain ⟨et,em⟩ := Prod.mk_inj.mp he
      subst t'
      have eh : h = m - (n':ℤ) := by omega
      subst h
      have he' := hop (b',n') ⟨hn',(section_active a t b' m q' _ n' hn' hb').mp hc⟩
      obtain ⟨eb,en⟩ := Prod.mk_inj.mp he'
      subst b'
      subst n'
      rw [hqu _ hb']

/-- Only a bounded range of parameters is needed. The property still
requires a mathematical proof for a concrete choice of matching. -/
def FiniteHorizontal (a : Matching) : Prop :=
  ∀ (t : Bool) (m p z : ℤ), 0 ≤ m → m < L → 0 ≤ p → p < 2 → 0 ≤ z → z < K →
    ∃! pair : Bool × ℕ, pair.2 ∈ cols t ∧ optionOK a t m p z pair.1 pair.2

theorem reduce_option (a : Matching) (t : Bool) (m p z : ℤ) (b : Bool) (n : ℕ) :
    optionOK a t (m%L) (p%2) (z%K) b n ↔ optionOK a t m p z b n := by
  have h := (Int.mod_modEq m L).sub_right (n:ℤ)
  have hk := h.of_dvd (show K ∣ L by decide)
  have hz := (Int.mod_modEq z K).sub_right (smallDigit t n:ℤ)
  have h4 := h.of_dvd (show (4:ℤ) ∣ L by decide)
  have hJ := h.of_dvd (show J ∣ L by decide)
  have hd := hz.sub hk
  unfold Int.ModEq at hk hz h4 hJ hd
  cases b
  · simp only [optionOK,Bool.false_eq_true,if_false,Int.ModEq,hk,Int.emod_emod]
  · simp only [optionOK,if_true,layer,h4,hJ,hz,hd]

theorem horizontal_of_finite {a : Matching} (hf : FiniteHorizontal a) : Horizontal a := by
  intro t m p z
  have h := hf t (m%L) (p%2) (z%K)
    (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))
    (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))
    (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))
  simpa only [reduce_option] using h

end PlanarTiling.Construction
