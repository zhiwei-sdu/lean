import PlanarTiling.SaturatedRow

/-! A projected zero gives simultaneous zero windows for the
original binary configuration on any progression. Finite products
of differences with steps in the zero set inherit these windows. -/
noncomputable section
namespace PlanarTiling.Average
open Shift Set Function Filter Corner
variable {s : Finset Plane} {w : Plane → Plane} {x p u d : Plane}
    {B : Config} {L : AddSubgroup Plane} {a : ℤ}

theorem quiet_product {l : Filter ℤ}
    (h : ∀ y, y-p ∈ L → ∀ᶠ n in l, B (y+n • u) = 0)
    (hw : ∀ j ∈ s, w j ∈ L) {y : Plane} (hy : y-p ∈ L) :
    ∀ᶠ n in l, Shift.piece B s w (y+n • u) = 0 := by
  induction s using Finset.induction_on generalizing y with
  | empty => rw [piece_empty]; exact h _ hy
  | @insert j s hj ih =>
    have ht k hk := hw k (Finset.mem_insert_of_mem (s := s) hk)
    have h1 : y+w j-p ∈ L := by
      rw [add_sub_right_comm]
      exact L.add_mem hy (hw j (Finset.mem_insert_self _ _))
    filter_upwards [ih ht hy,ih ht h1] with n hn hn'
    rw [piece_insert B w hj,delta_apply,add_right_comm y (n • u),hn,hn',sub_self]

theorem quiet_filter (hb : Binary B) (ha : a ≠ 0)
    (h : ∀ y, y-p ∈ L → project u (realOf B) y = 0) :
    ∃ l : Ultrafilter ℤ, ∀ y, y-p ∈ L → ∀ᶠ n in (l : Filter ℤ), B (y+n • (a • u)) = 0 := by
  obtain ⟨l,hl⟩ := zeros_realize ha
  refine ⟨l,fun y hy => ?_⟩
  have hf : Sparse (trace (realOf B) y u) := by
    refine ⟨(Bdd.realOf hb.limited).trace _ _,h y hy,fun n => ?_⟩
    rcases hb (y+n • u) with hn|hn <;> simp only [trace,realOf,hn] <;> norm_num
  filter_upwards [hl _ hf] with n hn
  rw [trace,realOf,Int.cast_eq_zero,mul_comm a n,mul_smul] at hn
  exact hn

theorem zero_span {f : Weight} (hf : Periodic f u) (hp : ∀ n : ℤ, f (p+n • d) = 0)
    (y : Plane) (hy : y-p ∈ spanL u d) : f y = 0 := by
  obtain ⟨a,b,he⟩ := hy
  rw [sub_eq_iff_eq_add.mp he,add_comm _ p,add_comm (a • u),← add_assoc,hf.zsmul a _,hp]

theorem integer_part {v : Plane} {m : ℕ} (hm : 0 < m) (hu : areaMap u d ≠ 0)
    (hv : areaMap v d ≠ 0) (hd : d ∈ lattice u v) :
    ∃ q : ℕ, 0 < q ∧ ∃ a b : ℤ, a ≠ 0 ∧
      (q*m) • d = a • u + b • v ∧ (q*m) • v ∈ spanL u (m • d) := by
  obtain ⟨r,s,he⟩ := hd
  have hr : r ≠ 0 := by
    intro h
    apply hv
    rw [he,h,zero_smul,zero_add,map_zsmul,area_self,smul_zero]
  have hs : s ≠ 0 := by
    intro h
    apply hu
    rw [he,h,zero_smul,add_zero,map_zsmul,area_self,smul_zero]
  let q := s.natAbs
  have hq : 0 < q := Int.natAbs_pos.mpr hs
  have hqm := Nat.mul_pos hq hm
  refine ⟨q,hq,(↑(q*m):ℤ)*r,(↑(q*m):ℤ)*s,mul_ne_zero (by exact_mod_cast hqm.ne') hr,?_,?_⟩
  · rw [he,smul_add,mul_smul (↑(q*m):ℤ) r,mul_smul (↑(q*m):ℤ) s,natCast_zsmul,natCast_zsmul]
  · let K := spanL u (m • d)
    have h1 : m • d ∈ K := lat_second _ _
    have h2 : m • (s • v) ∈ K := by
      rw [he,smul_add] at h1
      exact K.add_mem_cancel_left (K.nsmul_mem (K.zsmul_mem (lat_first _ _) r) m) |>.mp h1
    obtain ⟨k,hk⟩ : s ∣ (q:ℤ) := Int.dvd_natAbs.mpr (dvd_refl _)
    rw [mul_smul,smul_comm q m,← natCast_zsmul v q,hk,mul_comm s k,mul_smul,smul_comm m k]
    exact K.zsmul_mem h2 k

end PlanarTiling.Average
