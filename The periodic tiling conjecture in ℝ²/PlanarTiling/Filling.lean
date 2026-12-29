import PlanarTiling.CommonStep

/-! A finite-alphabet system of site and row equations. The only
remaining freedom along d comes from the two endpoints 0 and 1. -/
noncomputable section
namespace PlanarTiling.Average
open Function Set Shift

def Bit (x : ℝ) := x = 0 ∨ x = 1

theorem Bit.unit {x : ℝ} (h : Bit x) : x ∈ Icc (0:ℝ) 1 := by
  rcases h with rfl|rfl <;> norm_num

theorem frac_endpoints {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (he : Phase.frac x = Phase.frac y) (hn : x ≠ y) : Bit x ∧ Bit y := by
  have h : Phase.frac (x-y) = 0 := by rw [map_sub,he,sub_self]
  obtain ⟨a,ha⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp h
  rw [zsmul_eq_mul,mul_one] at ha
  have he1 : -1 ≤ a ∧ a ≤ 1 := by
    have hc : (-1:ℝ) ≤ a ∧ (a:ℝ) ≤ 1 := by constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
    exact_mod_cast hc
  have hh : a ≠ 0 := fun h0 => hn (sub_eq_zero.mp (ha.symm.trans (by simp [h0])))
  rcases (show a = -1 ∨ a = 1 by omega) with rfl|rfl
  · norm_num at ha
    exact ⟨Or.inl (by linarith [hy.2,hx.1]),Or.inr (by linarith [hx.1,hy.2])⟩
  · norm_num at ha
    exact ⟨Or.inr (by linarith [hx.2,hy.1]),Or.inl (by linarith [hx.2,hy.1])⟩

structure Filling (C : Board) (s : Finset Plane) (v : Plane → Plane)
    (d : Plane) (b : Weight) (H : Plane → Weight) : Prop where
  binary : ∀ x, Bit (b x)
  sites : support b ⊆ C.E
  meets : C.Meets b
  step : ∀ i ∈ s, v i ∈ C.allowed
  transverse : ∀ i ∈ s, areaMap (v i) d ≠ 0
  permit : d ∈ C.allowed
  shared : Shared s v d
  band : ∀ i ∈ s, ∀ x, H i x ∈ Icc (0:ℝ) 1
  grid : ∀ i ∈ s, support (H i) ⊆ C.E
  along : ∀ i ∈ s, Periodic (H i) (v i)
  modulo : ∀ i ∈ s, Periodic (fun x => Phase.frac (H i x)) d
  rows : ∀ i ∈ s, C.RowStable (v i) d (H i)
  variation : ∀ e, Shared s v e → ∀ x,
    b (x+e) - b x = ∑ i ∈ s, (H i (x+e) - H i x)

variable {C : Board} {s : Finset Plane} {v : Plane → Plane}
    {d : Plane} {b : Weight} {H : Plane → Weight}

theorem Pattern.filling (P : Pattern C) :
    ∃ m : ℕ, 0 < m ∧ Filling C P.s P.v (m • P.d) (realOf P.B) P.h := by
  obtain ⟨m,hm,h⟩ := P.common_step
  refine ⟨m,hm,?_,?_,Board.meets_of_eq P.sites P.exact_cover,P.allowed,
    fun i hi => area_nsmul_ne (P.transversal i hi) hm,C.allowed.nsmul_mem P.permitted _,
    P.shared.nsmul m,fun i _ => P.h_range i,fun _ hi => P.h_support hi,fun i _ => P.h_period i,
    fun i hi => (h i hi).1,fun i hi => (h i hi).2,
    fun _ he => project_variation P.bdd (product_integer_zero P.kill) he⟩
  · intro x
    rcases P.binary x with h|h <;> simp only [Bit,realOf,h] <;> norm_num
  · intro x hx
    exact P.sites (fun he => hx (by simp only [realOf,he,Int.cast_zero]))

namespace Filling
variable (F : Filling C s v d b H) {i : Plane}

include F in
theorem values (hi : i ∈ s) : (range (H i)).Finite := by
  have hs := C.sites_local _ (domain_bdd (v i) d)
  apply (((hs.image (H i)).insert 0).insert 1).subset
  rintro _ ⟨x,rfl⟩
  by_cases hx : x ∈ C.E
  · obtain ⟨y,hy,a,n,rfl⟩ :=
      domain_rep (F.transverse i hi) (F.step _ hi).1 F.permit.1 hx
    have he : Phase.frac (H i (y+a • v i+n • d)) = Phase.frac (H i y) :=
      ((F.modulo i hi).zsmul n _).trans (congrArg Phase.frac ((F.along i hi).zsmul a y))
    by_cases hh : H i (y+a • v i+n • d) = H i y
    · rw [hh]
      exact Or.inr (Or.inr ⟨y,hy,rfl⟩)
    rcases (frac_endpoints (F.band _ hi _) (F.band _ hi _) he hh).1 with h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  exact Or.inr (Or.inl (notMem_support.mp (fun h => hx (F.grid _ hi h))))

end Filling
end PlanarTiling.Average
