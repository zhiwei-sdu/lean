import PlanarTiling.Tickets

namespace PlanarTiling.Slots.Ticket

def Hole1 (m : ℤ) := m%9 < 3 ∧ m%25 < 5 ∧ m%7 = 0

theorem oneUnique {m : ℤ} {a d : Ticket} (hj : a.j true = d.j true)
    (ha : a.Hit true m) (hd : d.Hit true m) : a = d := by
  obtain ⟨ae,al,ax,ay⟩ := (a.hitOne m).mp ha
  obtain ⟨de,dl,dx,dy⟩ := (d.hitOne m).mp hd
  have he := ae.trans de.symm
  have hl := al.trans dl.symm
  have hr := a.rep
  have hs := d.rep
  unfold Bound at hr hs
  change 7*a.b+a.r = 7*d.b+d.r at hj
  have hb : a.b = d.b := by omega
  rw [he,hl,hb] at ax ay
  have hx := ax.trans dx.symm
  rw [hx] at ay
  exact eqn he hl hb (by omega) (by omega)

theorem oneOutside {m : ℤ} {a : Ticket} (ha : a.Hit true m) : ¬ Hole1 m := by
  obtain ⟨_,al,ax,ay⟩ := (a.hitOne m).mp ha
  rintro ⟨h3,h5,h7⟩
  have h := a.box
  unfold Right Bound at h
  rw [h7] at al
  rw [al] at ax ay
  simp [digitX] at ax
  have hz : a.w/5 = 0 := by omega
  rw [hz] at ay
  simp [digitY] at ay
  omega

theorem oneExists {m k : ℤ} (hk : Bound k 105) (hm : ¬ Hole1 m) :
    ∃ a : Ticket, a.j true = k ∧ a.Hit true m := by
  let e := m%2
  let l := m%7
  let b := k/7
  let u := (m-digitX l b e)%9/3
  let v := (m-digitY l b e u)%25/5
  have hu : Bound u 3 := by unfold Bound u; omega
  have hv : Bound v 5 := by unfold Bound v; omega
  let w := 5*u+v
  have h : Right e l b w := by
    unfold Bound at hu hv hk
    refine ⟨by unfold Bound e; omega,by unfold Bound l; omega,by unfold Bound b; omega,
      by unfold Bound w; omega,?_⟩
    by_cases hl : l = 0
    · right
      intro hw
      unfold w at hw
      have eu : u = 0 := by omega
      have ev : v = 0 := by omega
      unfold v at ev
      rw [hl,eu] at ev
      simp [digitY] at ev
      unfold u at eu
      rw [hl] at eu
      simp [digitX] at eu
      exact hm ⟨by omega,by omega,hl⟩
    · exact Or.inl hl
  obtain ⟨z,i,hp⟩ := h.plan
  let a : Ticket := ⟨e,l,b,w,z,i,k%7,hp,by unfold Bound; omega⟩
  refine ⟨a,?_,(a.hitOne m).mpr ⟨rfl,rfl,?_,?_⟩⟩
  · change 7*(k/7)+k%7=k
    omega
  · change w/5 = u
    unfold Bound at hu hv
    unfold w; omega
  · change w%5 = (m-digitY l b e (w/5))%25/5
    unfold Bound at hu hv
    rw [show w/5 = u by unfold w; omega]
    change w%5 = v
    unfold w; omega

end PlanarTiling.Slots.Ticket
