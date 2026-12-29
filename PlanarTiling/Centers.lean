import PlanarTiling.Obstruction
import PlanarTiling.Reading
import PlanarTiling.TwoLattices

/-! Equation (6.1). The matching is a parameter. The two-rate coset
presentation does not require an assumption about the area or the covering. -/

noncomputable section
open Set
namespace PlanarTiling.Construction
open Masks Reading

abbrev Matching := ℤ → ℤ → ℤ → ℤ → Prop

def Active (Mch : Matching) (b : Bool) (h q : ℤ) : Prop :=
  if b then Mch (h%4) (h%J) (layer q) (layer (q-h))
  else h % K = 0 ∧ q % 2 = 0

def Slope (b : Bool) : ℝ := if b then beta else 0

def center (b : Bool) (h q : ℤ) : Plane :=
  ((h:ℝ), Slope b * h + (q:ℝ) / D)

def centers (Mch : Matching) : Region :=
  {x | ∃ b h q, Active Mch b h q ∧ center b h q = x}

def ExcludesZero (Mch : Matching) : Prop := ∀ p i j, ¬ Mch p 0 i j

theorem active_mod (Mch : Matching) (b : Bool) (h q : ℤ) :
    Active Mch b (h % N) (q % D) ↔ Active Mch b h q := by
  have hh : h % (N:ℤ) ≡ h [ZMOD K] :=
    (Int.mod_modEq h _).of_dvd (by decide)
  have hq : q % (D:ℤ) ≡ q [ZMOD K] :=
    (Int.mod_modEq q _).of_dvd (by decide)
  cases b
  · change (_ % K = 0 ∧ _ % 2 = 0) ↔ _
    rw [Int.emod_emod_of_dvd _ (show (2:ℤ) ∣ (D:ℤ) by decide),
        Int.emod_emod_of_dvd _ (show K ∣ (N:ℤ) by decide)]
    rfl
  · simp only [Active,if_true,layer]
    rw [Int.emod_emod_of_dvd _ (show (4:ℤ) ∣ (N:ℤ) by decide),
        Int.emod_emod_of_dvd _ (show J ∣ (N:ℤ) by decide),
        show q % (D:ℤ) % K = q%K from hq,
        show (q % (D:ℤ) - h % (N:ℤ)) % K = (q-h)%K from hq.sub hh]

theorem center_unique {Mch : Matching} (hm : ExcludesZero Mch)
    {b c : Bool} {h q g r : ℤ}
    (a : Active Mch b h q) (a' : Active Mch c g r)
    (he : center b h q = center c g r) : b = c ∧ h = g ∧ q = r := by
  have eh : (h:ℝ) = (g:ℝ) := congrArg Prod.fst he
  have h' : h = g := by exact_mod_cast eh
  subst g
  have diff : ∀ y z, Active Mch false h y → Active Mch true h z → False := by
    intro y z u v
    have hz : h%K = 0 := u.1
    have hj : h%J = 0 := by
      rw [← Int.emod_emod_of_dvd h (show J ∣ K by decide), hz, Int.zero_emod]
    simp only [Active,if_true,hj] at v
    exact hm _ _ _ v
  have eb : b = c := by
    cases b <;> cases c
    · rfl
    · exact False.elim (diff _ _ a a')
    · exact False.elim (diff _ _ a' a)
    · rfl
  subst c
  have hy := congrArg Prod.snd he
  simp only [center, add_right_inj] at hy
  have hr := (div_left_inj' (show (D:ℝ) ≠ 0 by rw [parameters.2.2.2]; norm_num)).mp hy
  exact ⟨rfl,rfl,by exact_mod_cast hr⟩

abbrev Address (Mch : Matching) :=
  {p : Bool × Fin N × Fin D // Active Mch p.1 p.2.1.val p.2.2.val}

def liftH {Mch : Matching} (p : Address Mch) (a : ℤ) :=
  (p.val.2.1.val : ℤ) + (N : ℤ)*a
def liftQ {Mch : Matching} (p : Address Mch) (a : ℤ) :=
  (p.val.2.2.val : ℤ) + (D : ℤ)*a

theorem lift_active {Mch : Matching} (p : Address Mch) (a b : ℤ) :
    Active Mch p.val.1 (liftH p b) (liftQ p a) := by
  rw [← active_mod]
  unfold liftH liftQ
  rw [Int.add_mul_emod_self_left,Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast p.val.2.1.isLt),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast p.val.2.2.isLt)]
  exact p.property

theorem lift_inj {m : ℕ} (hm : 0 < m) {i j : Fin m} {a b : ℤ}
    (h : (i.val:ℤ) + (m:ℤ)*a = (j.val:ℤ) + (m:ℤ)*b) : i = j ∧ a = b := by
  have p : 0 < (m:ℤ) := by exact_mod_cast hm
  have e := (Int.ediv_emod_unique (a := (j.val:ℤ) + m*b) (q := a) (r := i.val) p).mpr
    ⟨h, by omega, by exact_mod_cast i.isLt⟩
  have f := (Int.ediv_emod_unique (a := (j.val:ℤ) + m*b) (q := b) (r := j.val) p).mpr
    ⟨rfl, by omega, by exact_mod_cast j.isLt⟩
  exact ⟨Fin.ext (Int.ofNat_inj.mp (e.2.symm.trans f.2)),e.1.symm.trans f.1⟩

def decode {Mch : Matching} (p : Address Mch × ℤ × ℤ) : Plane :=
  center p.1.val.1 (liftH p.1 p.2.2) (liftQ p.1 p.2.1)

theorem decode_injective {Mch : Matching} (hm : ExcludesZero Mch) :
    Function.Injective (decode (Mch := Mch)) := by
  rintro ⟨p,a,b⟩ ⟨q,c,d⟩ h
  obtain ⟨er,eh,eq⟩ := center_unique hm (lift_active p a b) (lift_active q c d) h
  obtain ⟨eu,eb⟩ := lift_inj (m := N) (by decide) eh
  obtain ⟨ev,ea⟩ := lift_inj (m := D) (by decide) eq
  have ep : p = q := Subtype.ext (Prod.ext er (Prod.ext eu ev))
  rw [ep,ea,eb]

theorem decode_range (Mch : Matching) : range (decode (Mch := Mch)) = centers Mch := by
  ext x
  constructor
  · rintro ⟨⟨p,a,b⟩,rfl⟩
    exact ⟨_,_,_,lift_active p a b,rfl⟩
  · rintro ⟨t,h,q,ha,rfl⟩
    have ih := Int.emod_nonneg h (show (N:ℤ) ≠ 0 by decide)
    have iq := Int.emod_nonneg q (show (D:ℤ) ≠ 0 by decide)
    let i : Fin N := ⟨(h%(N:ℤ)).toNat,(Int.toNat_lt ih).mpr (Int.emod_lt_of_pos _ (by decide))⟩
    let j : Fin D := ⟨(q%(D:ℤ)).toNat,(Int.toNat_lt iq).mpr (Int.emod_lt_of_pos _ (by decide))⟩
    have ha' : Active Mch t i.val j.val := by
      simp only [i,j,Int.toNat_of_nonneg ih,Int.toNat_of_nonneg iq]
      exact (active_mod Mch t h q).mpr ha
    refine ⟨(⟨(t,i,j),ha'⟩,q / (D:ℤ),h / (N:ℤ)),?_⟩
    simp only [decode,liftH,liftQ,i,j,Int.toNat_of_nonneg ih,Int.toNat_of_nonneg iq,
      Int.emod_add_mul_ediv]

def second (b : Bool) : Plane := ((N:ℝ), Slope b*N)

theorem decode_eq {Mch : Matching} (p : Address Mch) (a b : ℤ) :
    decode (p,a,b) =
      center p.val.1 p.val.2.1.val p.val.2.2.val + a • ((0:ℝ),(1:ℝ)) + b • second p.val.1 := by
  have hD : (D : ℝ) ≠ 0 := by rw [parameters.2.2.2]; norm_num
  ext <;> simp [decode,liftH,liftQ,center,second,zsmul_eq_mul]
  all_goals field_simp
  all_goals ring

theorem present_centers {Mch : Matching} (hm : ExcludesZero Mch)
    (hf : ¬ Full (centers Mch)) :
    ∃ P : Presentation, P.Realizes (centers Mch) ∧ P.Two := by
  classical
  let p₀ : Address Mch := ⟨(false,⟨0,by decide⟩,⟨0,by decide⟩), by
    change (0:ℤ)%K = 0 ∧ (0:ℤ)%2 = 0
    decide⟩
  obtain ⟨m,⟨e⟩⟩ := Finite.exists_equiv_fin (Address Mch)
  let P : Presentation := {
    n := m
    positive := Nat.zero_lt_of_lt (e p₀).isLt
    u := (0,1)
    w := (N,0)
    orthogonal := by simp
    independent := by simp [det,parameters.2.2.1]
    offset := fun i => center (e.symm i).val.1 (e.symm i).val.2.1.val (e.symm i).val.2.2.val
    shear := fun i => Slope (e.symm i).val.1 * N }
  have ho : ∀ i, P.other i = second (e.symm i).val.1 := by
    intro i
    ext <;> simp [P,Presentation.other,second]
  let E := Equiv.prodCongr e.symm (Equiv.refl (ℤ × ℤ))
  have hp : P.point = decode ∘ E := by
    funext q
    obtain ⟨i,a,b⟩ := q
    rw [Presentation.point,ho]
    exact (decode_eq (e.symm i) a b).symm
  have hr : range P.point = centers Mch := by
    rw [hp,E.surjective.range_comp, decode_range]
  refine ⟨P, ⟨?_,hr.symm⟩, P.two_of_not_full (second false) (second true) ?_ (hr.symm ▸ hf)⟩
  · rw [hp]
    exact (decode_injective hm).comp E.injective
  · intro i
    rw [ho]
    cases (e.symm i).val.1 <;> simp

end PlanarTiling.Construction
