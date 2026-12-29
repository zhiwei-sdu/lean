import PlanarTiling.LiftTablePeriods

/-! Finite fundamental-domain representatives for the two periodic parts.
The resulting presentation contains exactly the two lattices stated in Section 2. -/
noncomputable section
namespace PlanarTiling.LiftTable
open Set CompactMasks

open Table

abbrev Address (E : ℤ → ℤ → ℤ → Prop) :=
  {p : Bool × Fin width × Fin D // Active E p.1 p.2.1.val p.2.2.val}

variable {E : ℤ → ℤ → ℤ → Prop}

def decode (p : Address E × ℤ × ℤ) : Plane :=
  center p.1.val.1 ((p.1.val.2.1.val:ℤ) + (width:ℤ)*p.2.2)
    ((p.1.val.2.2.val:ℤ) + (D:ℤ)*p.2.1)

theorem decode_active (he : Good E) (p : Address E) (a b : ℤ) :
    Active E p.val.1 ((p.val.2.1.val:ℤ) + (width:ℤ)*b) ((p.val.2.2.val:ℤ) + (D:ℤ)*a) :=
  (active_translate he _ _ _ _ _).mpr p.property

theorem center_unique (he : Good E) {e f : Bool} {h q g r : ℤ}
    (ha : Active E e h q) (hb : Active E f g r)
    (hc : center e h q = center f g r) : e = f ∧ h = g ∧ q = r := by
  have h₁ : (h:ℝ) = (g:ℝ) := congrArg Prod.fst hc
  have eq : h = g := by exact_mod_cast h₁
  subst g
  have ef : e = f := by
    cases e <;> cases f
    · rfl
    · exact (active_exclusion he hb (show h%(k:ℤ) = 0 ∧ q%2 = 0 from ha).1).elim
    · exact (active_exclusion he ha (show h%(k:ℤ) = 0 ∧ r%2 = 0 from hb).1).elim
    · rfl
  subst f
  have h₂ := congrArg Prod.snd hc
  simp only [center,add_right_inj] at h₂
  have eq' := (div_left_inj' positive_D.ne').mp h₂
  exact ⟨rfl,rfl,by exact_mod_cast eq'⟩

theorem injective (he : Good E) : Function.Injective (decode (E := E)) := by
  rintro ⟨p,a,b⟩ ⟨q,c,d⟩ h
  obtain ⟨ht,hu,hv⟩ := center_unique he (decode_active he p a b) (decode_active he q c d) h
  obtain ⟨hi,hb⟩ := Construction.lift_inj (m := width) (by decide) hu
  obtain ⟨hj,ha⟩ := Construction.lift_inj (m := D) (by decide) hv
  have hp : p = q := Subtype.ext (Prod.ext ht (Prod.ext hi hj))
  rw [hp,ha,hb]

theorem decode_branch (he : Good E) {e : Bool} {x : Plane} (hx : x ∈ branch E e) :
    ∃ (p : Address E) (a b : ℤ), p.val.1 = e ∧ decode (p,a,b) = x := by
  obtain ⟨h,q,ha,rfl⟩ := hx
  have ih := Int.emod_nonneg h (show (width:ℤ) ≠ 0 by decide)
  have iq := Int.emod_nonneg q (show (D:ℤ) ≠ 0 by decide)
  let i : Fin width := ⟨(h%(width:ℤ)).toNat,
    (Int.toNat_lt ih).mpr (Int.emod_lt_of_pos _ (by decide))⟩
  let j : Fin D := ⟨(q%(D:ℤ)).toNat,(Int.toNat_lt iq).mpr (Int.emod_lt_of_pos _ (by decide))⟩
  let a := q/(D:ℤ)
  let b := h/(width:ℤ)
  have hi : (i.val:ℤ)+(width:ℤ)*b = h := by
    simp only [i,b,Int.toNat_of_nonneg ih,Int.emod_add_mul_ediv]
  have hj : (j.val:ℤ)+(D:ℤ)*a = q := by
    simp only [j,a,Int.toNat_of_nonneg iq,Int.emod_add_mul_ediv]
  have hp : Active E e i.val j.val := (active_translate he _ _ _ a b).mp (by rwa [hi,hj])
  exact ⟨⟨(e,i,j),hp⟩,a,b,rfl,by simp only [decode,hi,hj]⟩

theorem range_eq (he : Good E) : range (decode (E := E)) = centers E := by
  ext x
  constructor
  · rintro ⟨⟨p,a,b⟩,rfl⟩
    exact ⟨_,_,_,decode_active he p a b,rfl⟩
  rintro ⟨e,h,q,ha,rfl⟩
  obtain ⟨p,a,b,_,hp⟩ := decode_branch he (e := e) (x := center e h q) ⟨h,q,ha,rfl⟩
  exact ⟨(p,a,b),hp⟩

/-- A finite set of origins suffices for each of the two named lattices. -/
theorem finite_union (he : Good E) (e : Bool) :
    ∃ S : Region, S.Finite ∧
      branch E e = ⋃ p ∈ S, (fun y => p + y) '' grid e := by
  let f := fun p : Address E => center p.val.1 p.val.2.1.val p.val.2.2.val
  refine ⟨f '' {p | p.val.1 = e}, (Set.toFinite _).image _, ?_⟩
  ext x
  simp only [mem_iUnion,mem_image,mem_setOf_eq,exists_prop]
  constructor
  · intro hx
    obtain ⟨p,a,b,hp,rfl⟩ := decode_branch he hx
    refine ⟨f p, ⟨p,hp,rfl⟩, a • up + b • step e,⟨a,b,rfl⟩,?_⟩
    rw [← hp,decode,center_translate]
  rintro ⟨_,⟨p,hp,rfl⟩,v,hv,rfl⟩
  apply (grid_period he e v hv (f p)).mp
  rw [← hp]
  exact ⟨_,_,p.property,rfl⟩

/-- An injective presentation using both specified lattices. -/
theorem presentation (he : Good E) :
    ∃ P : Presentation, P.Realizes (centers E) ∧ P.Two ∧
      range (fun i => lattice P.u (P.other i)) = {grid false,grid true} := by
  classical
  have both (e : Bool) : ∃ p : Address E, p.val.1 = e := by
    obtain ⟨_,hx⟩ := nonempty he e
    obtain ⟨p,_,_,hp,_⟩ := decode_branch he hx
    exact ⟨p,hp⟩
  obtain ⟨p₀,_⟩ := both false
  obtain ⟨m,⟨f⟩⟩ := Finite.exists_equiv_fin (Address E)
  let P : Presentation := {
    n := m
    positive := Nat.zero_lt_of_lt (f p₀).isLt
    u := up
    w := ((width:ℝ),0)
    orthogonal := by simp [up]
    independent := independent false
    offset := fun i => center (f.symm i).val.1 (f.symm i).val.2.1.val (f.symm i).val.2.2.val
    shear := fun i => offset (f.symm i).val.1 width }
  have ho : ∀ i, P.other i = step (f.symm i).val.1 := by
    intro i
    ext <;> simp [P,Presentation.other,step,up]
  let F := Equiv.prodCongr f.symm (Equiv.refl (ℤ × ℤ))
  have hp : P.point = decode ∘ F := by
    funext q
    obtain ⟨i,a,b⟩ := q
    rw [Presentation.point,ho,add_assoc]
    exact (center_translate (f.symm i).val.1 (f.symm i).val.2.1.val
      (f.symm i).val.2.2.val a b).symm
  have hr : range P.point = centers E := by
    rw [hp,F.surjective.range_comp,range_eq he]
  have hg : range (fun i => lattice P.u (P.other i)) = {grid false,grid true} := by
    have mem (e : Bool) : grid e ∈ range (fun i => lattice P.u (P.other i)) := by
      obtain ⟨p,p₁⟩ := both e
      refine ⟨f p,?_⟩
      change lattice P.u (P.other (f p)) = grid e
      rw [ho,f.symm_apply_apply,p₁]
      rfl
    ext L
    constructor
    · rintro ⟨i,rfl⟩
      change lattice P.u (P.other i) ∈ ({grid false,grid true} : Set Region)
      rw [ho]
      cases (f.symm i).val.1
      · exact Or.inl rfl
      · exact Or.inr rfl
    rintro (rfl|h)
    · exact mem false
    · exact (show L = grid true from h).symm ▸ mem true
  refine ⟨P, ⟨?_,hr.symm⟩, ⟨_,_,grid_ne,hg⟩,hg⟩
  rw [hp]
  exact (injective he).comp F.injective

theorem two_lattices (he : Good E) :
    ∃ P : Presentation, P.Realizes (centers E) ∧ P.Two := by
  obtain ⟨P,hp,ht,_⟩ := presentation he
  exact ⟨P,hp,ht⟩

end PlanarTiling.LiftTable
