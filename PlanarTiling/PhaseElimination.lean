import PlanarTiling.QuietLattice

/-! An active partner contradicts the vanishing seen from the
first direction. This proves periodicity modulo one without any
choice of rational representatives. -/
noncomputable section
namespace PlanarTiling.Average.Pattern
open Function Set Filter Shift Corner
variable {C : Board} (P : Pattern C) {i j p : Plane}

theorem quiet_partner (hi : i ∈ P.s) (hj : j ∈ P.s) (hne : j ≠ i)
    {m : ℕ} (hm : 0 < m) (hp : ∀ n : ℤ, P.h i (p+n • (m • P.d)) = 0) :
    Phase.Cyclic (phase (trace (P.h j) p P.d)) := by
  obtain ⟨q,hq,a,b,ha,hq',hv⟩ :=
    integer_part hm (P.transversal i hi) (P.transversal j hj) (P.shared i hi j hj hne)
  let K := spanL (P.v i) (m • P.d)
  let d := (q*m) • P.d
  have hd : d ∈ K := by
    unfold d
    rw [mul_smul]
    exact K.nsmul_mem (lat_second _ _) _
  obtain ⟨w,hw⟩ := P.shared.align hj
  let v := fun k => (↑(q*m):ℤ) • w k
  have hw' : Aligned (P.s.erase j) P.v v (P.v j) d := by
    have h := hw.mul (↑(q*m):ℤ)
    rw [natCast_zsmul] at h
    exact h
  have hs (k : Plane) (hk : k ∈ P.s.erase j) : v k ∈ K := by
    obtain ⟨r,hr⟩ := hw.same k hk
    unfold v
    rw [hr,smul_add,smul_comm (↑(q*m):ℤ) r,natCast_zsmul,natCast_zsmul]
    exact K.add_mem hd (K.zsmul_mem hv r)
  obtain ⟨l,hl⟩ := quiet_filter P.binary ha (zero_span (P.h_period i) hp)
  let M := Shift.piece P.B (P.s.erase j) v
  have hi' : Invariant M (P.v j) := piece_dilate_inv hj P.kill hw'.mult
  let f := trace (P.h j) p d
  let k := (P.s.erase j).card
  have he (n : ℤ) : drop1^[k] f n = realOf M (p+n • d) := P.higher hj hw' p n
  have hf : phase (drop1^[k] f) = 0 := by
    funext n
    rw [phase,he,realOf,Phase.frac_int]
    rfl
  have hr (n : ℤ) : ∀ᶠ r in (l : Filter ℤ), drop1^[k] f (n+r) = 0 := by
    have hh : p+n • d-p ∈ K := by rw [add_sub_cancel_left]; exact K.zsmul_mem hd n
    filter_upwards [quiet_product hl hs hh] with r hr
    change M _ = 0 at hr
    have he' : r • d = r • (a • P.v i) + (r*b) • P.v j := by
      rw [show d = _ from hq',smul_add,mul_smul r b]
    rw [he,realOf,add_smul,← add_assoc,he',← add_assoc,hi'.zsmul _ _,hr,Int.cast_zero]
  have hx := quiet_constant ((P.h_bdd j).trace p d) hf l hr
  have hy : Phase.sample (q*m) (phase (trace (P.h j) p P.d)) = phase f := by
    funext n
    simp only [f,d,Phase.sample,phase,trace,mul_comm (↑(q*m):ℤ) n,mul_smul,natCast_zsmul]
  exact Phase.cyclic_of_sample (P.polynomial hj p) (Nat.mul_pos hq hm)
    (Phase.cyclic_of_const (hy.trans hx))

theorem phase_cyclic (hi : i ∈ P.s) (x : Plane) :
    Phase.Cyclic (phase (trace (P.h i) x P.d)) := by
  by_contra ha
  obtain ⟨j,hj,hne,p,hp,m,hm,he⟩ := P.partner_zero hi ha
  exact hp (P.quiet_partner hi hj hne hm he)

end PlanarTiling.Average.Pattern
