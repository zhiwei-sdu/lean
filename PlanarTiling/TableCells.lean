import PlanarTiling.TableInterface

/-! Appendix A, Steps 2 and 3. The label r encodes (r₃,r₅) as 5r₃+r₅.
Use the six consecutive pairs starting at 3, and order the fourteen
ordinary positions of a 3-by-5 array row by row. -/
namespace PlanarTiling.Table
namespace Cell

def mag (p n : ℤ) := if 2*n < p then n else p-n
def sign (p n : ℤ) := if 2*n < p then (0 : ℤ) else 1
def signed (p a d : ℤ) := if d = 0 then a else p-a

def active (l s u : ℤ) : Prop := l ≠ 0 ∨ s ≠ 0 ∨ u ≠ 0

def side (l s u : ℤ) :=
  if l ≠ 0 then sign 7 l else if s ≠ 0 then sign 3 s else sign 5 u

def label (e l s i j : ℤ) :=
  if l ≠ 0 then
    if 5*i+j = 0 then 2-e else 3+6*e+2*(mag 7 l-1)+(5*i+j-1)/7
  else if s ≠ 0 ∧ j ≠ 0 then 2-e else 0

def slot (e l s u i j : ℤ) :=
  if l ≠ 0 then
    if 5*i+j = 0 then mag 7 l-1 else (5*i+j-1)%7
  else if s ≠ 0 then
    if j ≠ 0 then j+2 else 1+3*e
  else 1+3*e+mag 5 u

def good (e r f : ℤ) : Prop :=
  (r = 0 ∧ 1+3*e ≤ f ∧ f ≤ 3+3*e) ∨
  (r = 2-e ∧ 0 ≤ f ∧ f < 7) ∨ (3+6*e ≤ r ∧ r < 9+6*e ∧ 0 ≤ f ∧ f < 7)

def eps (r f : ℤ) :=
  if r = 0 then (f-1)/3 else if r = 1 ∨ r ≥ 9 then 1 else 0

theorem good_iff {e r f : ℤ} (he : 0 ≤ e ∧ e < 2) (hr : 0 ≤ r ∧ r < 15)
    (hf : 0 ≤ f ∧ f < 7) :
    good e r f ↔ (r ≠ 0 ∨ f ≠ 0) ∧ e = eps r f := by
  unfold good eps
  split_ifs <;> omega

theorem signed_spec (p a d : ℤ) (ha : 0 < a ∧ 2*a < p) (hd : 0 ≤ d ∧ d < 2) :
    0 < signed p a d ∧ signed p a d < p ∧
    mag p (signed p a d) = a ∧ sign p (signed p a d) = d := by
  unfold mag sign signed
  split_ifs <;> omega

theorem signed_inv {p n : ℤ} (hp : p%2 = 1) (_hn : 0 < n ∧ n < p) :
    signed p (mag p n) (sign p n) = n := by
  unfold signed mag sign
  split_ifs <;> omega

def position (e r f : ℤ) := 1+7*((r-(3+6*e))%2)+f

def readL (e d r f : ℤ) :=
  if r = 0 then 0
  else if r = 2-e then (if f < 3 then signed 7 (f+1) d else 0)
  else signed 7 ((r-(3+6*e))/2+1) d

def readI (ip e d r f : ℤ) :=
  if r = 0 then (if f = 1+3*e then (ip-signed 3 1 d)%3 else ip)
  else if r = 2-e then (if f < 3 then 0 else (ip-signed 3 1 d)%3)
  else position e r f / 5

def readJ (jp e d r f : ℤ) :=
  if r = 0 then (if f = 1+3*e then 0 else (jp-signed 5 (f-(1+3*e)) d)%5)
  else if r = 2-e then (if f < 3 then 0 else f-2)
  else position e r f % 5

def enc (ip jp e l i j d r f : ℤ) : Prop :=
  let s := (ip-i)%3
  let u := (jp-j)%5
  active l s u ∧ d = side l s u ∧ r = label e l s i j ∧ f = slot e l s u i j

theorem decode {ip jp e l i j d r f : ℤ}
    (he : 0 ≤ e ∧ e < 2) (hl : 0 ≤ l ∧ l < 7) (hi : 0 ≤ i ∧ i < 3)
    (hj : 0 ≤ j ∧ j < 5) (hip : 0 ≤ ip ∧ ip < 3) (_hjp : 0 ≤ jp ∧ jp < 5)
    (h : enc ip jp e l i j d r f) :
    good e r f ∧ l = readL e d r f ∧ i = readI ip e d r f ∧ j = readJ jp e d r f := by
  obtain ⟨ha,rfl,rfl,rfl⟩ := h
  unfold active at ha
  unfold label slot side
  by_cases hl' : l ≠ 0
  · simp only [if_pos hl']
    have h7 := signed_inv (p:=7) (n:=l) (by decide) (by omega)
    by_cases hz : 5*i+j = 0
    · simp only [if_pos hz]
      unfold good readL readI readJ
      simp only [if_neg (show 2-e ≠ 0 by omega),ite_true]
      have hmag : mag 7 l - 1 < 3 := by unfold mag; split <;> omega
      rw [if_pos hmag,if_pos hmag,if_pos hmag]
      rw [show mag 7 l - 1 + 1 = mag 7 l by omega, h7]
      have ht : 0 ≤ mag 7 l - 1 := by unfold mag; split <;> omega
      refine ⟨Or.inr (Or.inl ⟨trivial,?_⟩),rfl,?_,?_⟩ <;> omega
    · simp only [if_neg hz]
      have hmag : 1 ≤ mag 7 l ∧ mag 7 l ≤ 3 := by unfold mag; split <;> omega
      unfold good readL readI readJ position
      simp only [if_neg (show 3+6*e+2*(mag 7 l-1)+(5*i+j-1)/7 ≠ 0 by omega),
        if_neg (show 3+6*e+2*(mag 7 l-1)+(5*i+j-1)/7 ≠ 2-e by omega)]
      rw [show (3+6*e+2*(mag 7 l-1)+(5*i+j-1)/7-(3+6*e))/2+1 = mag 7 l by omega, h7]
      rw [show (3+6*e+2*(mag 7 l-1)+(5*i+j-1)/7-(3+6*e))%2 = (5*i+j-1)/7 by omega]
      rw [show 1+7*((5*i+j-1)/7)+(5*i+j-1)%7 = 5*i+j by omega]
      refine ⟨Or.inr (Or.inr ?_),rfl,?_,?_⟩ <;> omega
  · simp only [if_neg hl']
    by_cases hs : (ip-i)%3 ≠ 0
    · simp only [if_pos hs]
      have h3 := signed_inv (p:=3) (n:=(ip-i)%3) (by decide) (by omega)
      rw [show mag 3 ((ip-i)%3) = 1 by unfold mag; split <;> omega] at h3
      by_cases hj' : j ≠ 0
      · simp only [if_pos hj', if_pos (And.intro hs hj')]
        unfold good readL readI readJ
        simp only [ite_true,if_neg (show 2-e ≠ 0 by omega),
          if_neg (show ¬ j+2 < 3 by omega)]
        rw [h3]
        refine ⟨Or.inr (Or.inl ⟨trivial,?_⟩),?_,?_,?_⟩ <;> omega
      · simp only [if_neg hj', if_neg (show ¬ ((ip-i)%3 ≠ 0 ∧ j ≠ 0) by omega)]
        unfold good readL readI readJ
        simp only [ite_true]
        rw [h3]
        refine ⟨Or.inl ⟨trivial,?_⟩,?_,?_,?_⟩ <;> omega
    · have h5 := signed_inv (p:=5) (n:=(jp-j)%5) (by decide) (by omega)
      have hm : 1 ≤ mag 5 ((jp-j)%5) ∧ mag 5 ((jp-j)%5) ≤ 2 := by
        unfold mag; split <;> omega
      simp only [if_neg hs, if_neg (show ¬ ((ip-i)%3 ≠ 0 ∧ j ≠ 0) by omega)]
      unfold good readL readI readJ
      simp only [ite_true,if_neg (show 1+3*e+mag 5 ((jp-j)%5) ≠ 1+3*e by omega)]
      rw [show 1+3*e+mag 5 ((jp-j)%5)-(1+3*e) = mag 5 ((jp-j)%5) by omega,h5]
      refine ⟨Or.inl ⟨trivial,?_⟩,?_,?_,?_⟩ <;> omega

theorem encode {ip jp e d r f : ℤ}
    (he : 0 ≤ e ∧ e < 2) (hd : 0 ≤ d ∧ d < 2)
    (hip : 0 ≤ ip ∧ ip < 3) (_hjp : 0 ≤ jp ∧ jp < 5) (h : good e r f) :
    ∃ l i j, (0 ≤ l ∧ l < 7) ∧ (0 ≤ i ∧ i < 3) ∧ (0 ≤ j ∧ j < 5) ∧
      enc ip jp e l i j d r f := by
  have slot3 (j : ℤ) (hj : 0 ≤ j ∧ j < 5) :
      ∃ i, (0 ≤ i ∧ i < 3) ∧ enc ip jp e 0 i j d
        (if j = 0 then 0 else 2-e) (if j = 0 then 1+3*e else j+2) := by
    obtain ⟨h1,h2,_,h4⟩ := signed_spec 3 1 d (by decide) hd
    refine ⟨(ip-signed 3 1 d)%3,by omega,?_⟩
    unfold enc
    dsimp only
    rw [show (ip-(ip-signed 3 1 d)%3)%3 = signed 3 1 d by omega]
    unfold active side label slot
    simp only [ne_eq,not_true_eq_false,ite_false]
    split_ifs <;> omega
  rcases h with ⟨rfl,h1,h2⟩|⟨rfl,h1,h2⟩|⟨h1,h2,h3,h4⟩
  · by_cases h : f = 1+3*e
    · obtain ⟨i,hi,hh⟩ := slot3 0 (by decide)
      refine ⟨0,i,0,by decide,hi,by decide,?_⟩
      simpa only [ite_true,h] using hh
    obtain ⟨ha,hb,hc,hd'⟩ := signed_spec 5 (f-(1+3*e)) d (by omega) hd
    let t := signed 5 (f-(1+3*e)) d
    refine ⟨0,ip,(jp-t)%5,by decide,hip,by omega,?_⟩
    unfold enc
    dsimp only
    rw [show (ip-ip)%3 = 0 by omega, show (jp-(jp-t)%5)%5 = t by unfold t; omega]
    unfold active side label slot
    simp only [ne_eq,not_true_eq_false,ite_false,false_and,true_and]
    unfold t
    omega
  · by_cases h : f < 3
    · obtain ⟨ha,hb,hc,hd'⟩ := signed_spec 7 (f+1) d (by omega) hd
      refine ⟨signed 7 (f+1) d,0,0,by omega,by decide,by decide,?_⟩
      unfold enc active side label slot
      dsimp only
      rw [if_pos (show signed 7 (f+1) d ≠ 0 by omega),
          if_pos (show signed 7 (f+1) d ≠ 0 by omega),
          if_pos (show signed 7 (f+1) d ≠ 0 by omega),
          if_pos (show (5:ℤ)*0+0=0 by decide),if_pos (show (5:ℤ)*0+0=0 by decide)]
      omega
    obtain ⟨i,hi,hh⟩ := slot3 (f-2) (by omega)
    rw [if_neg (show f-2 ≠ 0 by omega),if_neg (show f-2 ≠ 0 by omega),
      show f-2+2=f by omega] at hh
    exact ⟨0,i,f-2,by decide,hi,by omega,hh⟩
  · let a := (r-(3+6*e))/2+1
    let p := position e r f
    have hp : 0 < p ∧ p < 15 := by unfold p position; omega
    obtain ⟨ha,hb,hc,hd'⟩ := signed_spec 7 a d (by unfold a; omega) hd
    refine ⟨signed 7 a d,p/5,p%5,by omega,by omega,by omega,?_⟩
    unfold enc active side label slot
    dsimp only
    have hn : signed 7 a d ≠ 0 := by omega
    simp only [if_pos hn,show 5*(p/5)+p%5=p by omega,if_neg (show p ≠ 0 by omega),hc,hd']
    refine ⟨Or.inl hn,trivial,?_,?_⟩ <;> unfold p position <;> try unfold a
    all_goals omega

end Cell
end PlanarTiling.Table
