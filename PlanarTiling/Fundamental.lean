import PlanarTiling.Local

/-! The full-period branch of Theorem A. Taking fractional parts in the
period basis produces a bounded transversal. Orthogonalization changes
the presentation of the second vector but leaves the vector fixed. -/

noncomputable section
open Set MeasureTheory
namespace PlanarTiling

def frame (u v p : Plane) : Plane := p.1 • u + p.2 • v
def coords (u v x : Plane) : Plane := (det x v / det u v, det u x / det u v)
def domain (u v : Plane) : Region :=
  frame u v '' (Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)

theorem domain_bdd (u v : Plane) : Bornology.IsBounded (domain u v) := by
  have hf : Continuous (frame u v) :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hk : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  apply (hk.image hf).isBounded.subset
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p,⟨⟨hp.1.1,hp.1.2.le⟩,⟨hp.2.1,hp.2.2.le⟩⟩,rfl⟩

variable {u v : Plane}

theorem frame_coords (hd : det u v ≠ 0) (x : Plane) : frame u v (coords u v x) = x := by
  ext <;> simp only [frame,coords,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  all_goals field_simp
  all_goals unfold det; ring

theorem coords_frame (hd : det u v ≠ 0) :
    Function.LeftInverse (coords u v) (frame u v) := by
  intro p
  apply Prod.ext
  · change det (frame u v p) v / det u v = p.1
    rw [div_eq_iff hd]
    simp only [det,frame,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  · change det u (frame u v p) / det u v = p.2
    rw [div_eq_iff hd]
    simp only [det,frame,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring

theorem shift_frame (u v p : Plane) (a b : ℤ) :
    frame u v p + a • u + b • v = frame u v (p.1+(a:ℝ),p.2+(b:ℝ)) := by
  simp only [frame,add_smul,Int.cast_smul_eq_zsmul]
  ac_rfl

theorem domain_unique (hd : det u v ≠ 0) {x y : Plane} (hx : x ∈ domain u v)
    (hy : y ∈ domain u v) {a b c d : ℤ} (h : x+a•u+b•v = y+c•u+d•v) :
    x = y ∧ a = c ∧ b = d := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  have orig := h
  rw [shift_frame,shift_frame] at h
  have eq := (coords_frame hd).injective h
  have recov {z : ℝ} (hz : z ∈ Ico (0:ℝ) 1) (m : ℤ) : ⌊z+(m:ℝ)⌋ = m := by
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith [hz.1,hz.2]
  have ea := congrArg (fun z : Plane => ⌊z.1⌋) eq
  have eb := congrArg (fun z : Plane => ⌊z.2⌋) eq
  change ⌊p.1+(a:ℝ)⌋ = ⌊q.1+(c:ℝ)⌋ at ea
  change ⌊p.2+(b:ℝ)⌋ = ⌊q.2+(d:ℝ)⌋ at eb
  rw [recov hp.1,recov hq.1] at ea
  rw [recov hp.2,recov hq.2] at eb
  subst c
  subst d
  exact ⟨add_right_cancel (add_right_cancel orig),rfl,rfl⟩

theorem domain_rep {Λ : Region} (hd : det u v ≠ 0) (hu : Period Λ u)
    (hv : Period Λ v) {x : Plane} (hx : x ∈ Λ) :
    ∃ y ∈ Λ ∩ domain u v, ∃ a b : ℤ, y + a • u + b • v = x := by
  let p := coords u v x
  let q : Plane := (Int.fract p.1,Int.fract p.2)
  have hq : q ∈ (Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1) :=
    ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,⟨Int.fract_nonneg _,Int.fract_lt_one _⟩⟩
  have ex : frame u v q + ⌊p.1⌋ • u + ⌊p.2⌋ • v = x := by
    rw [shift_frame]
    have eq : (q.1+(⌊p.1⌋:ℝ),q.2+(⌊p.2⌋:ℝ)) = p := by
      simp only [q,Int.fract,sub_add_cancel,Prod.mk.eta]
    rw [eq]
    exact frame_coords hd x
  refine ⟨frame u v q,⟨?_,⟨q,hq,rfl⟩⟩,⌊p.1⌋,⌊p.2⌋,ex⟩
  apply ((hu.int_mul ⌊p.1⌋) _).mpr
  apply ((hv.int_mul ⌊p.2⌋) _).mpr
  rwa [ex]

theorem full_realizes {Ω Λ : Region} (ha : Admissible Ω) (hc : Covers Ω Λ)
    (hf : Full Λ) : ∃ P : Presentation, P.Realizes Λ := by
  classical
  obtain ⟨u,v,hd,hu,hv⟩ := hf
  let S := Λ ∩ domain u v
  have fs : S.Finite := centers_finite ha hc (domain_bdd u v)
  letI : Fintype ↥S := fs.fintype
  obtain ⟨m,⟨e⟩⟩ := Finite.exists_equiv_fin ↥S
  obtain ⟨_,x,⟨hx,_⟩,_⟩ := hc.2.exists
  obtain ⟨y,hy,_⟩ := domain_rep hd hu hv hx
  let r := (u.1*v.1 + u.2*v.2)/(u.1^2+u.2^2)
  have hn : u.1^2+u.2^2 ≠ 0 := by
    intro h
    have h1 : u.1 = 0 := by nlinarith [sq_nonneg u.2]
    have h2 : u.2 = 0 := by nlinarith [sq_nonneg u.1]
    exact hd (by simp [det,h1,h2])
  let P : Presentation := {
    n := m
    positive := Nat.zero_lt_of_lt (e ⟨y,hy⟩).isLt
    u := u
    w := v - r • u
    orthogonal := by
      simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,r]
      field_simp
      ring
    independent := by
      have eq : det u (v - r • u) = det u v := by
        simp only [det,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
        ring
      rwa [eq]
    offset := fun i => (e.symm i).val
    shear := fun _ => r }
  let f := fun q : Fin m × ℤ × ℤ => (e.symm q.1).val + q.2.1 • u + q.2.2 • v
  have hp : P.point = f := by
    funext q
    simp [Presentation.point,Presentation.other,P,f]
  refine ⟨P,?_⟩
  unfold Presentation.Realizes
  rw [hp]
  constructor
  · rintro ⟨i,a,b⟩ ⟨j,c,d⟩ he
    obtain ⟨eq,ea,eb⟩ := domain_unique hd (e.symm i).property.2 (e.symm j).property.2
      (a := a) (b := b) (c := c) (d := d) he
    have ij := e.symm.injective (Subtype.ext eq)
    rw [ij,ea,eb]
  · apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨t,ht,a,b,ez⟩ := domain_rep hd hu hv hz
      refine ⟨(e ⟨t,ht⟩,a,b),?_⟩
      simpa only [f,Equiv.symm_apply_apply] using ez
    · rintro _ ⟨⟨i,a,b⟩,rfl⟩
      exact ((hv.int_mul b) _).mp (((hu.int_mul a) _).mp (e.symm i).property.1)

theorem implication_184_209 (hp : Problem184) : Problem209 := by
  apply A_implies_209
  intro Ω ht
  obtain ⟨Λ,hc,hf⟩ := hp Ω ht
  exact ⟨Λ,hc,full_realizes ht.1 hc hf⟩

end PlanarTiling
