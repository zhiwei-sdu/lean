import PlanarTiling.SliceTotal
import PlanarTiling.Edges

/-! Simultaneous labels on the unquotiented corner equation. We only
need one nonvertical generator and a rational vertical return. -/
noncomputable section
namespace PlanarTiling.Shift
open Corner Set Function Masks
variable {u v : Plane} {t : ℝ} {c : ℤ} {Λ : Region}

theorem second_zero {q : Flat →+ ℝ} (hu : u.1 ≠ 0) (ht : 0 < t)
    (hm : (0,t) ∈ lattice u v) (h1 : q (proj 0 0 u) = 0)
    (h2 : q (proj 0 0 (0,t)) = 0) : q (proj 0 0 v) = 0 := by
  obtain ⟨m,n,e⟩ := hm
  have hn : n ≠ 0 := by
    intro h
    rw [h,zero_smul,add_zero] at e
    have h' := congrArg Prod.fst e
    change (0:ℝ) = (m • u).1 at h'
    rw [Prod.smul_fst,zsmul_eq_mul] at h'
    have hz : m = 0 := by exact_mod_cast (mul_eq_zero.mp h'.symm).resolve_right hu
    rw [hz,zero_smul] at e
    exact ht.ne' (congrArg Prod.snd e)
  rw [e,map_add,map_zsmul,map_zsmul,map_add,map_zsmul,map_zsmul,h1,smul_zero,
    zero_add,zsmul_eq_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left (Int.cast_ne_zero.mpr hn)

theorem horizontal_flat (hu : u.1 ≠ 0) (ht : 0 < t) (hm : (0,t) ∈ lattice u v)
    {ρ : ℝ →ₗ[ℚ] ℝ} (hr : ρ u.1 = 0) :
    ∃ q : Flat →+ ℝ, q (proj 0 0 u) = 0 ∧ q (proj 0 0 v) = 0 ∧
      ∀ x y : ℝ, q (proj 0 0 (x,y)) = ρ x := by
  let w : Plane →+ ℝ :=
    { toFun := fun z => ρ z.1
      map_zero' := map_zero ρ
      map_add' := fun x y => map_add ρ x.1 y.1 }
  exact ⟨w.comp back,hr,second_zero (q := w.comp back) hu ht hm hr (map_zero ρ),
    fun _ _ => rfl⟩

def HeightRule (q : Flat →+ ℝ) (r : ℝ) : Prop :=
  ∀ (x : ℝ) (n : ℕ) (k : ℤ),
      q (proj 0 0 (x,(k:ℝ)/D + beta*n)) = r*x + n

theorem oblique_flat (hu : u.1 ≠ 0) (ht : 0 < t) (hm : (0,t) ∈ lattice u v)
    (hc : (c:ℝ) = D*t) :
    ∃ (q : Flat →+ ℝ) (r : ℝ), q (proj 0 0 u) = 0 ∧ q (proj 0 0 v) = 0 ∧ HeightRule q r := by
  obtain ⟨ρ,h1,hα⟩ := cut_function
  obtain ⟨p,r,he⟩ := edge_axis_label (s := u.2) hu (show ρ alpha ≠ 0 by rw [hα]; norm_num) h1 hc
  let F := proj u (0,t)
  let q := p.comp (F.comp back)
  have hq (x : Plane) : q (proj 0 0 x) = p (F x) := rfl
  have hz (x : Plane) (hx : x ∈ lattice u (0,t)) : q (proj 0 0 x) = 0 := by
    have h : F x = 0 := (QuotientAddGroup.eq_zero_iff x).mpr hx
    rw [hq,h,map_zero]
  have hh := hz _ (lat_first _ _)
  exact ⟨q,r,hh,second_zero hu ht hm hh (hz _ (lat_second _ _)),he⟩

theorem cut_or_unit (d : ℝ) :
    ∃ ρ : ℝ →ₗ[ℚ] ℝ, ρ d = 0 ∧ ((ρ 1 = 0 ∧ ρ alpha = 1) ∨ ρ 1 = 1) := by
  obtain ⟨ρ,h1,hα⟩ := cut_function
  by_cases h : ρ d = 0
  · exact ⟨ρ,h,Or.inl ⟨h1,hα⟩⟩
  refine ⟨LinearMap.id - (d/ρ d) • ρ,?_,Or.inr ?_⟩
  · simp only [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [div_mul_cancel₀ _ h,sub_self]
  · simp [h1]

end PlanarTiling.Shift
