import PlanarTiling.Tickets

namespace PlanarTiling.Slots.Ticket

def Hole0 (m : ℤ) := m%3 = 0 ∧ m%5 = 0 ∧ m%49 < 7

theorem zeroFiber {a : Ticket} (hz : a.z = 0) : a.l = 0 ∧
    a.slot = 7*a.i+a.r ∧ Bound a.slot 630 ∧ a.s = 3*a.e+1+a.slot/210 := by
  have h := a.ok
  have g := a.ok.left
  have r := a.rep
  unfold Plan Right Bound at h
  unfold Left Allowed Bound at g
  unfold Bound at r
  have eq : a.slot = 7*a.i+a.r := if_pos hz
  exact ⟨by omega,eq,by unfold Bound; omega,if_pos hz⟩

theorem otherFiber {a : Ticket} (hz : a.z ≠ 0) :
    a.slot = a.i ∧ Bound a.slot 210 ∧ a.s = a.r := by
  have g := a.ok.left
  unfold Left Allowed Bound at g
  have eq : a.slot = a.i := if_neg hz
  exact ⟨eq,by unfold Bound; omega,if_neg hz⟩

theorem zeroOutside {m : ℤ} {a : Ticket} (ha : a.Hit false m) : ¬ Hole0 m := by
  obtain ⟨_,hz,hs⟩ := (a.hitZero m).mp ha
  rintro ⟨h3,h5,h7⟩
  rw [fiber,h3,h5] at hz
  obtain ⟨hl,_,h,he⟩ := zeroFiber hz
  rw [hl,row,Int.sub_zero,he] at hs
  have hp := a.box.1
  unfold Bound at h hp
  omega

theorem slot_eq {x y : ℤ} (hj : x%105 = y%105)
    (hbit : x/105%2 = y/105%2) (hhi : x/210 = y/210) : x = y := by
  have h (a : ℤ) : a/105/2 = a/210 := by omega
  rw [← h,← h] at hhi
  omega

theorem zeroUnique {m : ℤ} {a d : Ticket} (hj : a.j false = d.j false)
    (ha : a.Hit false m) (hd : d.Hit false m) : a = d := by
  obtain ⟨ab,az,ar⟩ := (a.hitZero m).mp ha
  obtain ⟨db,dz,dr⟩ := (d.hitZero m).mp hd
  have hz := az.trans dz.symm
  change a.slot%105 = d.slot%105 at hj
  have ea := a.box.1
  have ed := d.box.1
  have ra := a.rep
  have rd := d.rep
  unfold Bound at ea ed ra rd
  have key : a.e = d.e ∧ a.i = d.i := by
    by_cases h0 : a.z = 0
    · obtain ⟨al,as',au,av⟩ := zeroFiber h0
      obtain ⟨dl,ds,du,dv⟩ := zeroFiber (hz.symm.trans h0)
      rw [al,av] at ar
      rw [dl,dv] at dr
      unfold Bound at au du
      have he : a.e = d.e := by omega
      rw [he] at ab ar
      have := slot_eq hj (ab.trans db.symm) (by omega)
      exact ⟨he,by omega⟩
    · obtain ⟨as',au,_⟩ := otherFiber h0
      obtain ⟨ds,du,_⟩ := otherFiber (show d.z ≠ 0 by omega)
      have ae := a.ok.left.1
      have de := d.ok.left.1
      unfold Allowed Bound at ae de
      have he : a.e = d.e := by omega
      rw [he] at ab
      unfold Bound at au du
      have := slot_eq hj (ab.trans db.symm) (by omega)
      exact ⟨he,by omega⟩
  obtain ⟨he,hi⟩ := key
  have hp := a.ok
  rw [he,hz,hi] at hp
  obtain ⟨hl,hb,hw⟩ := hp.uniqueLeft d.ok
  apply eqn he hl hb hw
  rw [hl] at ar
  by_cases h0 : a.z = 0
  · obtain ⟨_,as',_,av⟩ := zeroFiber h0
    obtain ⟨_,ds,_,dv⟩ := zeroFiber (hz.symm.trans h0)
    rw [he] at ab
    have := slot_eq hj (ab.trans db.symm) (by omega)
    omega
  · have := (otherFiber h0).2.2
    have := (otherFiber (show d.z ≠ 0 by omega)).2.2
    omega

theorem slot_decomp {k b : ℤ} (hk : Bound k 105) (hb : Bound b 2) (s : ℤ) :
    let v := 210*s+105*b+k
    v%105=k ∧ v/105%2=b ∧ v/210=s := by
  unfold Bound at hk hb
  dsimp only
  have e : (210*s+105*b+k)/105 = 2*s+b := by omega
  rw [e]
  omega

theorem parity {z : ℤ} (h : Bound z 15) (hz : z ≠ 0) :
    ∃ e, Allowed e z := by
  unfold Bound at h
  unfold Allowed Bound
  by_cases hc : z = 2 ∨ (3 ≤ z ∧ z ≤ 8)
  · exact ⟨0,by omega⟩
  · have hpos : 1 ≤ z := by omega
    exact ⟨1,by omega⟩

theorem zeroExists {m k : ℤ} (hk : Bound k 105) (hm : ¬ Hole0 m) :
    ∃ a : Ticket, a.j false = k ∧ a.Hit false m := by
  have hb (e : ℤ) : Bound (bit m e) 2 := by unfold bit Bound; omega
  have hf : Bound (fiber m) 15 := by unfold fiber Bound; omega
  by_cases h0 : fiber m = 0
  · let t := m%49/7
    let e := (t-1)/3
    let s := (t-1)%3
    let v := 210*s+105*bit m e+k
    have ht : 1 ≤ t ∧ t < 7 := by
      unfold Hole0 at hm
      unfold fiber at h0
      unfold t; omega
    have he : Bound e 2 := by unfold Bound e; omega
    have hbit := hb e
    have hv : 0 ≤ v ∧ v < 630 := by
      unfold Bound at hbit hk
      unfold v s; omega
    have hL : Left e 0 (v/7) :=
      ⟨⟨he,Or.inl rfl⟩,Or.inl ⟨rfl,by unfold Bound; omega⟩⟩
    obtain ⟨l,b,w,hp⟩ := hL.plan
    let a : Ticket := ⟨e,l,b,w,0,v/7,v%7,hp,by unfold Bound; omega⟩
    obtain ⟨hl,ha,_,hs⟩ := zeroFiber (show a.z = 0 from rfl)
    have huv : a.slot = v := by
      rw [ha]
      change 7*(v/7)+v%7=v
      omega
    obtain ⟨h1,h2,h3⟩ := slot_decomp hk hbit s
    refine ⟨a,?_,(a.hitZero m).mpr ⟨?_,h0.symm,?_⟩⟩
    · change a.slot%105 = k
      rw [huv]; exact h1
    · rw [huv]; exact h2
    · rw [hs,hl,huv,show v/210=s from h3,row,Int.sub_zero]
      change 3*e+1+s=t
      unfold e s; omega
  · obtain ⟨e,he⟩ := parity hf h0
    let v := 210*0+105*bit m e+k
    have hbit := hb e
    have hv : Bound v 210 := by
      unfold Bound at hbit hk ⊢
      unfold v; omega
    obtain ⟨l,b,w,hp⟩ := Left.plan (show Left e (fiber m) v from
      ⟨he,Or.inr ⟨h0,hv⟩⟩)
    let a : Ticket := ⟨e,l,b,w,fiber m,v,row m l,hp,by unfold Bound row; omega⟩
    obtain ⟨ha,_,hs⟩ := otherFiber (show a.z ≠ 0 from h0)
    obtain ⟨h1,h2,_⟩ := slot_decomp hk hbit 0
    refine ⟨a,?_,(a.hitZero m).mpr ⟨?_,rfl,hs⟩⟩
    · change a.slot%105 = k
      rw [ha]; exact h1
    · rw [ha]; exact h2

end PlanarTiling.Slots.Ticket
