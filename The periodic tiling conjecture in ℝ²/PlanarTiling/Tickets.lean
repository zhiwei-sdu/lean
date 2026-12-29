import PlanarTiling.Slots
import PlanarTiling.Digits

/-! Inverting each placement using the coordinates of the point to cover. -/
namespace PlanarTiling.Slots

structure Ticket where
  e : ℤ
  l : ℤ
  b : ℤ
  w : ℤ
  z : ℤ
  i : ℤ
  r : ℤ
  ok : Plan e l b w z i
  rep : Bound r 7

def fiber (m : ℤ) := 5*(m%3)+m%5
def bit (m e : ℤ) := (m-e)%4/2
def row (m l : ℤ) := (m-l)%49/7
def digitX (l b e : ℤ) := if l = 0 ∨ b = 14 then 0 else (2+6*e+l)/5
def digitY (l b e u : ℤ) :=
  if l = 0 then (if 3 ≤ b ∧ 1 ≤ u then 2-e else 0)
  else if b = 14 then 2-e else (2+6*e+l)%5

namespace Ticket

def slot (a : Ticket) := if a.z = 0 then 7*a.i+a.r else a.i
def j (a : Ticket) (t : Bool) := if t then 7*a.b+a.r else a.slot%105
def p (a : Ticket) := a.e+2*(a.slot/105%2)
def x (a : Ticket) := a.z/5+3*(a.w/5)
def y (a : Ticket) := a.z%5+5*(a.w%5)
def s (a : Ticket) := if a.z = 0 then 3*a.e+1+a.slot/210 else a.r
def h (a : Ticket) := a.l+7*a.s

theorem box (a : Ticket) : Right a.e a.l a.b a.w := a.ok.1

theorem eqn {a d : Ticket} (he : a.e = d.e) (hl : a.l = d.l)
    (hb : a.b = d.b) (hw : a.w = d.w) (hr : a.r = d.r) : a = d := by
  have H := a.ok
  rw [he,hl,hb,hw] at H
  obtain ⟨hz,hi⟩ := H.uniqueRight d.ok
  cases a; cases d; congr

theorem bound (a : Ticket) (t : Bool) : Bound (a.j t) 105 := by
  have b := a.box.2.2.1
  have r := a.rep
  unfold Bound at b r ⊢
  cases t <;> simp only [j,if_true,Bool.false_eq_true,if_false] <;> omega

theorem zRange (a : Ticket) : Bound a.z 15 := by
  have h := a.ok.left.1
  unfold Allowed Bound at h
  unfold Bound
  omega

theorem sRange (a : Ticket) : Bound a.s 7 := by
  have h := a.ok.left
  have hr := a.rep
  unfold Left Allowed Bound at h
  unfold Bound at hr ⊢
  unfold s slot
  split <;> omega

theorem digits (a : Ticket) :
    a.z/5 = digitX a.l a.b a.e ∧ a.z%5 = digitY a.l a.b a.e (a.w/5) := by
  have hh := a.ok
  unfold Plan Right Bound at hh
  unfold digitX digitY
  split_ifs <;> omega

def Hit (a : Ticket) (t : Bool) (m : ℤ) : Prop :=
  if t then (m-a.p)%2 = 0 ∧ (m-a.x)%9 < 3 ∧ (m-a.y)%25 < 5 ∧ (m-a.h)%7 = 0
  else (m-a.p)%4 < 2 ∧ (m-a.x)%3 = 0 ∧ (m-a.y)%5 = 0 ∧ (m-a.h)%49 < 7

theorem hitZero (a : Ticket) (m : ℤ) : a.Hit false m ↔
    a.slot/105%2 = bit m a.e ∧ a.z = fiber m ∧ a.s = row m a.l := by
  have zr := a.zRange
  have sr := a.sRange
  unfold Bound at zr sr
  simp only [Hit,Bool.false_eq_true,if_false,p,x,y,h,bit,row,fiber,sub_add_eq_sub_sub]
  rw [high2 _ _ (by omega),high7 _ _ sr,Int.sub_mul_emod_self_left,
    Int.sub_mul_emod_self_left,lowDigit,lowDigit,Int.emod_emod,
    Int.emod_eq_of_lt (show 0 ≤ a.z/5 by omega) (show a.z/5 < 3 by omega)]
  have u : a.z = fiber m → a.z/5 = m%3 ∧ a.z%5 = m%5 := by
    intro h
    unfold fiber at h
    exact (Int.ediv_emod_unique (a := a.z) (q := m%3) (r := m%5) (by decide : (0:ℤ)<5)).mpr
      ⟨by omega,by omega,by omega⟩
  unfold fiber at u
  constructor
  · rintro ⟨hb,hx,hy,hs⟩
    exact ⟨hb.symm,by rw [hx,hy]; omega,hs.symm⟩
  · rintro ⟨hb,hz,hs⟩
    exact ⟨hb.symm,(u hz).1.symm,(u hz).2.symm,hs.symm⟩

theorem hitOne (a : Ticket) (m : ℤ) : a.Hit true m ↔
    a.e = m%2 ∧ a.l = m%7 ∧
    a.w/5 = (m-digitX a.l a.b a.e)%9/3 ∧
    a.w%5 = (m-digitY a.l a.b a.e (a.w/5))%25/5 := by
  have h0 := a.box
  unfold Right Bound at h0
  simp only [Hit,if_true,p,x,y,h,sub_add_eq_sub_sub]
  rw [high3 _ _ (by omega),high5 _ _ (by omega),Int.sub_mul_emod_self_left,
    Int.sub_mul_emod_self_left,lowDigit,lowDigit,a.digits.1,a.digits.2]
  omega

end Ticket
end PlanarTiling.Slots
