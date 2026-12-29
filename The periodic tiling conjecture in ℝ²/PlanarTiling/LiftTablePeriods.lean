import PlanarTiling.LiftTableCover
import PlanarTiling.Graph

/-! The two periodic parts of the constructed set of centers. We use the
common horizontal step 4k. Neither part is empty for a valid table. -/
noncomputable section
namespace PlanarTiling.LiftTable
open Set CompactMasks

open Table

def branch (E : ℤ → ℤ → ℤ → Prop) (e : Bool) : Region :=
  {x | ∃ h q, Active E e h q ∧ center e h q = x}

def width : ℕ := 4*k
def up : Plane := (0,1)
def step (e : Bool) : Plane := ((width:ℝ), offset e width)
def grid (e : Bool) := lattice up (step e)

variable {E : ℤ → ℤ → ℤ → Prop}

theorem centers_union (E : ℤ → ℤ → ℤ → Prop) :
    centers E = branch E false ∪ branch E true := by
  ext
  simp only [centers,branch,mem_setOf_eq,mem_union,Bool.exists_bool]

theorem active_exclusion (he : Good E) {h q : ℤ} (ha : Active E true h q) :
    h%(k:ℤ) ≠ 0 := by
  intro hz
  have h₀ : 0 ∈ indices false :=
    (mem₀ _).mpr ⟨0,by unfold Base₀; decide,0,Or.inl rfl,by simp [column]⟩
  have hsel : Select E false h q 0 := by
    refine ⟨h₀,?_⟩
    simpa only [Bool.false_eq_true,if_false,Nat.cast_zero,sub_zero] using
      (show E h q (q-h) from ha)
  exact he.select_off hsel
    ((allowed_congr false (show h ≡ 0 [ZMOD (k:ℤ)] by simpa [Int.ModEq] using hz)).mpr
      (by unfold Allowed; decide))

theorem disjoint (he : Good E) : Disjoint (branch E false) (branch E true) := by
  apply disjoint_left.mpr
  rintro _ ⟨h,q,ha,rfl⟩ ⟨g,r,hb,hc⟩
  have e : (g:ℝ) = (h:ℝ) := congrArg Prod.fst hc
  have e' : g = h := by exact_mod_cast e
  subst g
  exact active_exclusion he hb (show h%(k:ℤ) = 0 ∧ q%2 = 0 from ha).1

theorem nonempty (he : Good E) (e : Bool) : (branch E e).Nonempty := by
  cases e
  · exact ⟨_,0,0,by simp [Active],rfl⟩
  obtain ⟨n,⟨_,h⟩,_⟩ := he.select_unique false 1 0 (by unfold Allowed; decide)
  exact ⟨_,1-n,0,h,rfl⟩

theorem active_translate (he : Good E) (e : Bool) (h q a b : ℤ) :
    Active E e (h + (width:ℤ)*b) (q + (D:ℤ)*a) ↔ Active E e h q := by
  have hh : h + (width:ℤ)*b ≡ h [ZMOD (width:ℤ)] := Int.add_mul_emod_self_left _ _ _
  have hq : q + (D:ℤ)*a ≡ q [ZMOD (D:ℤ)] := Int.add_mul_emod_self_left _ _ _
  have hk := hh.of_dvd (show (k:ℤ) ∣ (width:ℤ) by decide)
  cases e
  · have h₂ := hq.of_dvd (show (2:ℤ) ∣ (D:ℤ) by decide)
    simp only [Active,Bool.false_eq_true,if_false,show _ % (k:ℤ) = h%(k:ℤ) from hk,
      show _ % 2 = q%2 from h₂]
  have hv := hq.of_dvd (show (k:ℤ) ∣ (D:ℤ) by decide)
  exact he.entry_congr (hh.of_dvd (show (4:ℤ) ∣ (width:ℤ) by decide)) hv (hv.sub hk)

theorem center_translate (e : Bool) (h q a b : ℤ) :
    center e (h + (width:ℤ)*b) (q + (D:ℤ)*a) =
      center e h q + (a • up + b • step e) := by
  have hd := positive_D.ne'
  cases e <;> ext <;> simp [center,offset,up,step,zsmul_eq_mul]
  all_goals field_simp
  all_goals ring

theorem grid_period (he : Good E) (e : Bool) (v : Plane) (hv : v ∈ grid e) :
    Period (branch E e) v := by
  obtain ⟨a,b,rfl⟩ := hv
  intro x
  constructor
  · rintro ⟨h,q,ha,rfl⟩
    exact ⟨_,_,(active_translate he e h q a b).mpr ha, center_translate e h q a b⟩
  rintro ⟨h,q,ha,hc⟩
  refine ⟨_,_,(active_translate he e h q (-a) (-b)).mpr ha,?_⟩
  rw [center_translate,hc,neg_zsmul,neg_zsmul]
  abel

theorem independent (e : Bool) : det up (step e) ≠ 0 := by
  norm_num [det,up,step,width,k]

theorem periodic_parts (he : Good E) (e : Bool) :
    (branch E e).Nonempty ∧ Period (branch E e) up ∧ Period (branch E e) (step e) :=
  ⟨nonempty he e,grid_period he e _ ⟨1,0,by simp⟩,grid_period he e _ ⟨0,1,by simp⟩⟩

theorem common (he : Good E) : Period (centers E) (0,1) := by
  intro x
  rw [centers_union]
  exact or_congr ((periodic_parts he false).2.1 x) ((periodic_parts he true).2.1 x)

theorem step_height : (step true).2 = alpha/D := by
  norm_num [step,width,offset,slope,k,D]
  ring

theorem grid_inter : grid false ∩ grid true = range (fun n : ℤ => (0,(n:ℝ))) := by
  ext v
  constructor
  · rintro ⟨⟨a,b,ha⟩,⟨c,d,hc⟩⟩
    have h : a • up + b • step false = c • up + d • step true := ha.symm.trans hc
    have hy := congrArg Prod.snd h
    simp only [Prod.snd_add,Prod.smul_snd] at hy
    simp only [step_height,
      show (step false).2 = 0 by rfl,show up.2 = 1 by rfl,zsmul_eq_mul,mul_one,
      mul_zero,add_zero] at hy
    have hd : d = 0 := by
      by_contra hn
      have hne : (d:ℝ) ≠ 0 := by exact_mod_cast hn
      apply Corner.alpha_ne_rat (((a:ℚ)-c)*D/d)
      push_cast
      rw [eq_div_iff hne]
      have hz := positive_D.ne'
      field_simp at hy
      linarith only [hy]
    rw [hc,hd,zero_smul,add_zero]
    exact ⟨c,by simp [up,zsmul_eq_mul]⟩
  rintro ⟨c,rfl⟩
  exact ⟨⟨c,0,by simp [up,zsmul_eq_mul]⟩,⟨c,0,by simp [up,zsmul_eq_mul]⟩⟩

theorem grid_ne : grid false ≠ grid true := by
  intro h
  have hv : step false ∈ grid false := ⟨0,1,by simp⟩
  have hi : step false ∈ grid false ∩ grid true := ⟨hv,h ▸ hv⟩
  rw [grid_inter] at hi
  obtain ⟨n,hn⟩ := hi
  have h₁ := congrArg Prod.fst hn
  norm_num [step,width,k] at h₁

end PlanarTiling.LiftTable
