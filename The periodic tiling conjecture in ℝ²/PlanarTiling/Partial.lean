import PlanarTiling.Pairs
import PlanarTiling.ReadOne
import PlanarTiling.ReadZero

/-! A proof of Lemma 5.1. The same tickets are read in two orders.
Equality of multiplicities follows from two bijections with the same fiber. -/
noncomputable section
namespace PlanarTiling.Construction
open Slots Reading

def code (a : Ticket) := (crt a.p a.x a.y a.h).choose

theorem mask_code (a : Ticket) (t : Bool) (m : ℤ) :
    A t (m-code a) ↔ a.Hit t m := by
  obtain ⟨hp,hx,hy,hh⟩ := (crt a.p a.x a.y a.h).choose_spec
  change code a ≡ a.p [ZMOD 4] at hp
  change code a ≡ a.x [ZMOD 9] at hx
  change code a ≡ a.y [ZMOD 25] at hy
  change code a ≡ a.h [ZMOD 49] at hh
  have he {n u v : ℤ} (h : u ≡ v [ZMOD n]) : (m-u)%n = (m-v)%n := h.sub_left m
  cases t <;> simp only [A,P,F,Ticket.Hit,if_true,Bool.false_eq_true,if_false]
  · rw [he hp,he (hx.of_dvd (show (3:ℤ) ∣ 9 by decide)),
      he (hy.of_dvd (show (5:ℤ) ∣ 25 by decide)),he hh]
  · rw [he (hp.of_dvd (show (2:ℤ) ∣ 4 by decide)),
      he hx,he hy,he (hh.of_dvd (show (7:ℤ) ∣ 49 by decide))]

theorem can_place (t : Bool) (i m : ℤ) (hi : Bound i 105) :
    ¬ F t m ↔ ∃ a : Ticket, a.j t = i ∧ A t (m-code a) := by
  simp only [mask_code]
  cases t
  · exact ⟨Ticket.zeroExists hi,fun ⟨_,_,ha⟩ => Ticket.zeroOutside ha⟩
  · exact ⟨Ticket.oneExists hi,fun ⟨_,_,ha⟩ => Ticket.oneOutside ha⟩

theorem only_ticket (t : Bool) (m : ℤ) (a b : Ticket) (hj : a.j t = b.j t)
    (ha : A t (m-code a)) (hb : A t (m-code b)) : a=b := by
  rw [mask_code] at ha hb
  cases t
  · exact Ticket.zeroUnique hj ha hb
  · exact Ticket.oneUnique hj ha hb

def AtCode (p r : ℤ) (a : Ticket) := code a%4=p ∧ code a%J=r

open Classical in
def family : Family := fun t p r =>
  (Finset.Ico (0 : ℤ) 105).filter fun i => ∃ a : Ticket, AtCode p r a ∧ a.j t = i

theorem family_iff (t : Bool) (p r i : ℤ) :
    i ∈ family t p r ↔ ∃ a : Ticket, AtCode p r a ∧ a.j t = i := by
  classical
  simp only [family,Finset.mem_filter,Finset.mem_Ico]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  obtain ⟨a,_,rfl⟩ := h
  exact a.bound t

theorem code_congr (a : Ticket) (t : Bool) (m c : ℤ)
    (h : AtCode (c%4) (c%J) a) : A t (m-code a) ↔ A t (m-c) :=
  A_congr t (Int.ModEq.sub_left m h.1) (Int.ModEq.sub_left m h.2)

def layerEquiv (t : Bool) (p r : ℤ) :
    {a : Ticket // AtCode p r a} ≃ ↥(family t p r) := by
  let f : {a : Ticket // AtCode p r a} → ↥(family t p r) := fun a =>
    ⟨a.val.j t,(family_iff _ _ _ _).mpr ⟨a.val,a.property,rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨a,ha⟩ ⟨b,hb⟩ h
    have h0 : A t (code a-code a) := by rw [sub_self]; cases t <;> unfold A P F <;> decide
    have h1 : AtCode (code a%4) (code a%J) b :=
      ⟨hb.1.trans ha.1.symm,hb.2.trans ha.2.symm⟩
    exact Subtype.ext (only_ticket t (code a) a b (congrArg Subtype.val h) h0
      ((code_congr b t _ _ h1).mpr h0))
  · rintro ⟨i,hi⟩
    obtain ⟨a,hp,rfl⟩ := (family_iff t p r i).mp hi
    exact ⟨⟨a,hp⟩,rfl⟩

theorem partial_family : PartialTilings family := by
  constructor
  · intro t p r i hi
    obtain ⟨a,_,rfl⟩ := (family_iff _ _ _ _).mp hi
    exact a.bound t
  · intro p r
    simpa using Fintype.card_congr ((layerEquiv false p r).symm.trans (layerEquiv true p r))
  · intro t i m h0 h1
    rw [can_place t i m ⟨h0,h1⟩]
    constructor
    · rintro ⟨a,he,ha⟩
      exact ⟨code a,ha,(family_iff _ _ _ _).mpr ⟨a,⟨rfl,rfl⟩,he⟩⟩
    · rintro ⟨c,hc,hf⟩
      obtain ⟨a,ha,hi⟩ := (family_iff _ _ _ _).mp hf
      exact ⟨a,hi,(code_congr a t m c ha).mpr hc⟩
  · rintro t i m c d ⟨hc,hf⟩ ⟨hd,hg⟩
    obtain ⟨a,ha,hi⟩ := (family_iff _ _ _ _).mp hf
    obtain ⟨b,hb,hj⟩ := (family_iff _ _ _ _).mp hg
    have he := only_ticket t m a b (hi.trans hj.symm) ((code_congr a t m c ha).mpr hc)
      ((code_congr b t m d hb).mpr hd)
    subst b
    exact ⟨ha.1.symm.trans hb.1,ha.2.symm.trans hb.2⟩

theorem lemma51 : Lemma51 := ⟨family,partial_family⟩

end PlanarTiling.Construction
